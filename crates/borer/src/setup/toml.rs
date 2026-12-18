//! Editing an `[mcp_servers.borer]` table in a TOML configuration's text.
//!
//! Codex and Grok Build keep their servers so. Without a TOML parser, the
//! table is appended, found by its header and taken out whole.

use std::fmt::Write as _;

use super::{Change, NAME};

/// A string as a TOML value: literal (`'...'`, no escapes, the readable
/// form of a Windows path) when it can be, else basic with escapes.
///
/// # Arguments
///
/// * `s` - The string.
pub(super) fn toml_string(s: &str) -> String {
    if s.contains('\'') || s.chars().any(char::is_control) {
        serde_json::Value::String(s.to_owned()).to_string()
    } else {
        format!("'{s}'")
    }
}

/// Removes spacing around dotted key parts and quotes around complete parts only.
///
/// # Arguments
///
/// * `key` - A table name or assignment key.
fn dotted_name(key: &str) -> String {
    let mut name = String::with_capacity(key.len());
    for (i, part) in key.split('.').enumerate() {
        if i != 0 {
            name.push('.');
        }
        let part = part.trim();
        let bare = part
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .or_else(|| part.strip_prefix('\'')?.strip_suffix('\''))
            .unwrap_or(part);
        name.push_str(bare);
    }
    name
}

/// Yields lines that start outside strings and arrays, with their original byte offsets.
///
/// # Arguments
///
/// * `text` - The TOML configuration.
///
/// # Errors
///
/// Reports unterminated strings and arrays that could hide a table boundary.
fn statements(text: &str) -> impl Iterator<Item = Result<(usize, &str), &'static str>> {
    let mut quote: Option<(u8, bool)> = None;
    let mut depth = 0usize;
    let mut offset = 0;
    text.split_inclusive('\n').filter_map(move |line| {
        let start = (quote.is_none() && depth == 0).then_some((offset, line));
        offset += line.len();
        let mut bytes = line.as_bytes();
        while let Some((&c, rest)) = bytes.split_first() {
            bytes = rest;
            if let Some((delimiter, multi)) = quote {
                if c == b'\\' && delimiter == b'"' {
                    bytes = bytes.get(1..).unwrap_or_default();
                } else if c == delimiter && (!multi || rest.starts_with(&[c, c])) {
                    if multi {
                        while let Some(tail) = bytes.strip_prefix(&[c]) {
                            bytes = tail;
                        }
                    }
                    quote = None;
                }
                continue;
            }
            match c {
                b'#' => break,
                b'[' => depth += 1,
                b']' => depth = depth.saturating_sub(1),
                b'\'' | b'"' => {
                    let multi = rest.strip_prefix(&[c, c]);
                    quote = Some((c, multi.is_some()));
                    bytes = multi.unwrap_or(rest);
                }
                _ => {}
            }
        }
        if matches!(quote, Some((_, false)))
            || (offset == text.len() && (quote.is_some() || depth != 0))
        {
            return Some(Err("unfinished string or array in TOML"));
        }
        start.map(Ok)
    })
}

/// Adds the `[mcp_servers.borer]` table to a `config.toml`'s text by
/// appending it, without a TOML parser.
///
/// Outside strings and arrays a line starting with `[` opens a table. A server
/// named `borer` is present when a header names `mcp_servers.borer` (or a
/// table below it), or a `borer` key sits in `[mcp_servers]` or as a
/// dotted key at the top.
///
/// # Arguments
///
/// * `text` - The file's text.
/// * `body` - The table's lines after its header, `\n`-separated
///   ([`super::client::Client::entry`]).
///
/// # Returns
///
/// The new text, or that a server named `borer` is already there.
///
/// # Errors
///
/// When `mcp_servers` is an inline table at the top, which a table appended
/// after it cannot extend, or a string or array is unfinished.
pub(super) fn add_toml(text: &str, body: &str) -> Result<Change, String> {
    let own = format!("mcp_servers.{NAME}");
    let mut table: Option<String> = None;
    for statement in statements(text) {
        let (_, line) = statement?;
        let line = line.trim();
        if let Some(name) = toml_header(line)? {
            if name == own || name.starts_with(&format!("{own}.")) {
                return Ok(Change::Present(toml_command(text)));
            }
            table = Some(name);
            continue;
        }
        let Some((key, _)) = line.split_once('=') else {
            continue;
        };
        let key = dotted_name(key);
        let present = match table.as_deref() {
            None => {
                if key == "mcp_servers" {
                    return Err(
                        "its mcp_servers is an inline table, which an appended table cannot extend"
                            .to_owned(),
                    );
                }
                key == own || key.starts_with(&format!("{own}."))
            }
            Some("mcp_servers") => key == NAME || key.starts_with(&format!("{NAME}.")),
            Some(_) => false,
        };
        if present {
            return Ok(Change::Present(None));
        }
    }
    let nl = if text.contains("\r\n") { "\r\n" } else { "\n" };
    let mut out = text.to_owned();
    if !out.is_empty() {
        if !out.ends_with('\n') {
            out.push_str(nl);
        }
        out.push_str(nl);
    }
    let _ = write!(out, "[{own}]{nl}");
    for line in body.lines() {
        let _ = write!(out, "{line}{nl}");
    }
    Ok(Change::Text(out))
}

/// Returns a normalized table name, or `None` for another line.
///
/// # Arguments
///
/// * `line` - One line of the file.
///
/// # Returns
///
/// The table path, or `None` for a line without a table header.
///
/// # Errors
///
/// When the server or its parent is an array of tables instead of a table.
fn toml_header(line: &str) -> Result<Option<String>, String> {
    let Some(header) = line.trim().strip_prefix('[') else {
        return Ok(None);
    };
    let array = header.strip_prefix('[');
    let (name, _) = array
        .unwrap_or(header)
        .split_once(']')
        .ok_or("unfinished TOML table")?;
    let name = dotted_name(name);
    if array.is_some() && (name == "mcp_servers" || name == format!("mcp_servers.{NAME}")) {
        return Err(format!("its {name} is an array of tables; edit it by hand"));
    }
    Ok(Some(name))
}

/// Reads the program the `[mcp_servers.borer]` table runs.
///
/// # Arguments
///
/// * `text` - A `config.toml`'s text.
///
/// # Returns
///
/// The `command` value of the table, or `None` when there is no such
/// table or it states no command as a plain string.
fn toml_command(text: &str) -> Option<String> {
    let own = format!("mcp_servers.{NAME}");
    let mut inside = false;
    for statement in statements(text) {
        let Ok((_, line)) = statement else {
            return None;
        };
        if let Some(name) = toml_header(line).ok()? {
            inside = name == own;
            continue;
        }
        let Some((key, value)) = line.split_once('=') else {
            continue;
        };
        if inside && key.trim() == "command" {
            let value = value.trim();
            if value.starts_with("'''") {
                return None;
            }
            return match value.strip_prefix('\'') {
                Some(rest) => rest.strip_suffix('\'').map(str::to_owned),
                None => serde_json::from_str::<String>(value).ok(),
            };
        }
    }
    None
}

/// Takes the `[mcp_servers.borer]` table, and its sub-tables, out of a
/// `config.toml`'s text, with the blank line `setup` put before it.
///
/// # Arguments
///
/// * `text` - The file's text.
///
/// # Returns
///
/// The text without the table.
///
/// # Errors
///
/// When the file has no such table: an entry spelled as a key inside
/// `[mcp_servers]` or as a dotted key is left to remove by hand. Unfinished strings,
/// unclosed arrays and noncontiguous tables are also left to edit by hand.
pub(super) fn remove_toml(text: &str) -> Result<String, String> {
    let own = format!("mcp_servers.{NAME}");
    let prefix = format!("{own}.");
    let mut start = None;
    let mut end = None;
    for statement in statements(text) {
        let (at, line) = statement?;
        let Some(name) = toml_header(line)? else {
            continue;
        };
        if name == own || name.starts_with(&prefix) {
            if end.is_some() {
                return Err(format!(
                    "its [{own}] tables are separated; remove {NAME} by hand"
                ));
            }
            start.get_or_insert(at);
        } else if start.is_some() {
            end.get_or_insert(at);
        }
    }
    let start =
        start.ok_or_else(|| format!("it has no [{own}] table; remove the {NAME} entry by hand"))?;
    let end = end.unwrap_or(text.len());
    let from = text[..start]
        .split_inclusive('\n')
        .next_back()
        .filter(|line| line.trim().is_empty())
        .map_or(start, |line| start - line.len());
    Ok(format!("{}{}", &text[..from], &text[end..]))
}

#[cfg(test)]
mod tests {
    use super::super::client::Client as _;
    use super::super::codex::Codex;
    use super::super::{Change, changed_text};
    use super::{add_toml, remove_toml, toml_command};

    /// The Codex table is appended after what is there, with a literal
    /// string for a path a literal can hold; a table already there, in any
    /// of its spellings, is found; an inline `mcp_servers` is refused.
    ///
    /// # Panics
    ///
    /// When the appended text differs, a present table is added again, or
    /// the inline table is not refused.
    #[test]
    fn the_codex_table_is_appended_once() {
        let old = "model = \"o4\"\n\n[mcp_servers.other]\ncommand = \"node\"";
        let new = changed_text(add_toml(old, &Codex.entry(r"C:\bin\borer.exe")));
        assert_eq!(
            new,
            "model = \"o4\"\n\n[mcp_servers.other]\ncommand = \"node\"\n\n[mcp_servers.borer]\ncommand = 'C:\\bin\\borer.exe'\nargs = []\nstartup_timeout_sec = 30\ntool_timeout_sec = 600\n"
        );
        assert_eq!(
            add_toml(&new, &Codex.entry("x")),
            Ok(Change::Present(Some(r"C:\bin\borer.exe".to_owned())))
        );
        assert_eq!(
            changed_text(add_toml("", &Codex.entry("/it's/borer"))),
            "[mcp_servers.borer]\ncommand = \"/it's/borer\"\nargs = []\nstartup_timeout_sec = 30\ntool_timeout_sec = 600\n"
        );
        assert_eq!(
            add_toml(
                "[mcp_servers.\"borer\"]\ncommand = 'x'\n",
                &Codex.entry("y")
            ),
            Ok(Change::Present(Some("x".to_owned())))
        );
        for present in [
            "[mcp_servers.borer.env]\nA = '1'\n",
            "[mcp_servers]\nborer = { command = 'x' }\n",
            "mcp_servers.borer.command = 'x'\n",
        ] {
            assert_eq!(
                add_toml(present, &Codex.entry("y")),
                Ok(Change::Present(None)),
                "{present}"
            );
        }
        assert!(
            add_toml(
                "mcp_servers = { a = { command = 'x' } }\n",
                &Codex.entry("y")
            )
            .expect_err("refused")
            .contains("inline table")
        );
        assert_eq!(
            changed_text(add_toml("[other]\nborer = 1\n", &Codex.entry("/b"))),
            "[other]\nborer = 1\n\n[mcp_servers.borer]\ncommand = '/b'\nargs = []\nstartup_timeout_sec = 30\ntool_timeout_sec = 600\n"
        );
    }

    /// Header-shaped text inside client settings cannot select or split a server.
    ///
    /// # Panics
    ///
    /// When a note is edited, an unrelated table is lost or a nested array is split.
    #[test]
    fn multiline_settings_survive_server_edits() {
        assert_eq!(
            toml_command("[mcp_servers.borer]\ncommand = '''\nother\n'''\n"),
            None
        );
        for quotes in ["'''", "\"\"\""] {
            let note = format!(
                "# [ignored] {quotes}\r\nnote = {quotes}\r\n[mcp_servers.borer]\r\ncommand = 'example'\r\n{quotes}\r\nmode = 'safe'\r\n"
            );
            let added = changed_text(add_toml(&note, &Codex.entry("real")));
            assert_eq!(toml_command(&added).as_deref(), Some("real"));
            assert_eq!(remove_toml(&added).expect("removed"), note);
            let inside = format!(
                "[mcp_servers.borer]\ntext = {quotes}\n[other]\n{quotes}\nargs = [\n['nested'],\n]\n[keep]\nx = 1\n"
            );
            assert_eq!(remove_toml(&inside).expect("removed"), "[keep]\nx = 1\n");
        }
    }

    /// Ambiguous boundaries leave the whole file untouched.
    ///
    /// # Panics
    ///
    /// When a broken value hides a neighbor or only half the server gets removed.
    #[test]
    fn removal_refuses_uncertain_table_boundaries() {
        for value in ["'unfinished", "\"unfinished", "'''unfinished", "[1,"] {
            let text = format!("[mcp_servers.borer]\ncommand = {value}\n[keep]\nx = 1\n");
            assert!(remove_toml(&text).is_err());
        }
        let split = "[mcp_servers.borer]\n[keep]\n[mcp_servers.borer.env]\n";
        assert!(remove_toml(split).is_err());
    }

    /// Refuses to edit a server declared as an array of tables.
    ///
    /// # Panics
    ///
    /// If setup treats one array element as the registered server.
    #[test]
    fn server_arrays_are_left_for_manual_editing() {
        for name in ["mcp_servers", "mcp_servers.borer", "mcp_servers.'borer'"] {
            let text = format!("[[{name}]]\ncommand = 'other'\n");
            assert!(add_toml(&text, &Codex.entry("ours")).is_err());
            assert!(remove_toml(&text).is_err());
            assert_eq!(toml_command(&text), None);
        }
    }

    /// Quoted dots and spaces belong to a different server, even beside our table.
    ///
    /// # Panics
    ///
    /// When a distinct key is mistaken for ours or its table disappears on removal.
    #[test]
    fn quoted_server_names_survive_setup() {
        for other in [
            r#"["mcp_servers.borer"]"#,
            r#"[mcp_servers."borer.notes"]"#,
            "[mcp_servers.'bo rer']",
        ] {
            let text = format!("{other}\ncommand = 'other'\n");
            let added = changed_text(add_toml(&text, &Codex.entry("x")));
            assert_eq!(remove_toml(&added).expect("removed"), text);
            let first = format!("['mcp_servers' . \"borer\"]\ncommand = 'x'\n{text}");
            assert_eq!(remove_toml(&first).expect("removed"), text);
        }
    }

    /// The Codex table comes out with its sub-tables and the blank line
    /// before it, and the command it runs reads in either string form; an
    /// entry spelled as a key is left to remove by hand.
    ///
    /// # Panics
    ///
    /// When the table, a neighbour or the command reads otherwise.
    #[test]
    fn the_codex_table_comes_out_whole() {
        let text = "model = 'o4'\n\n[mcp_servers.borer]\ncommand = \"C:\\\\b.exe\"\nargs = []\n[mcp_servers.borer.env]\nA = '1'\n[other]\nx = 1\n";
        assert_eq!(toml_command(text).as_deref(), Some(r"C:\b.exe"));
        assert_eq!(
            remove_toml(text).expect("removed"),
            "model = 'o4'\n[other]\nx = 1\n"
        );
        assert_eq!(
            toml_command("[mcp_servers.borer]\ncommand = '/b'\n").as_deref(),
            Some("/b")
        );
        assert!(remove_toml("[mcp_servers]\nborer = { command = 'x' }\n").is_err());
    }
}
