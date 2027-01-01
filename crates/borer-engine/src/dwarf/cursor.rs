//! Bounded reads within a single DWARF section.

/// One read position in one section.
pub(super) struct Cursor<'a> {
    /// The bytes being read.
    pub(super) bytes: &'a [u8],
    /// The next byte to read.
    pub(super) at: usize,
}

impl<'a> Cursor<'a> {
    /// Starts a cursor at `at`.
    ///
    /// # Arguments
    ///
    /// * `bytes` - The section.
    /// * `at` - Where to start.
    pub(super) fn new(bytes: &'a [u8], at: usize) -> Self {
        Self { bytes, at }
    }

    /// Whether the cursor has reached `end` or the end of the section.
    ///
    /// # Arguments
    ///
    /// * `end` - The unit's end offset.
    pub(super) fn done(&self, end: usize) -> bool {
        self.at >= end || self.at >= self.bytes.len()
    }

    /// Reads one byte.
    pub(super) fn u8(&mut self) -> Option<u8> {
        let b = *self.bytes.get(self.at)?;
        self.at += 1;
        Some(b)
    }

    /// Reads `n` little-endian bytes as an unsigned value.
    ///
    /// # Arguments
    ///
    /// * `n` - Byte count, at most eight.
    pub(super) fn uint(&mut self, n: usize) -> Option<u64> {
        let end = self.at.checked_add(n)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        let mut v = 0u64;
        for (k, b) in slice.iter().enumerate().take(8) {
            v |= u64::from(*b) << (k * 8);
        }
        Some(v)
    }

    /// Skips `n` bytes, failing when they are not there.
    ///
    /// # Arguments
    ///
    /// * `n` - How many bytes to pass over.
    pub(super) fn skip(&mut self, n: usize) -> Option<()> {
        let end = self.at.checked_add(n)?;
        if end > self.bytes.len() {
            return None;
        }
        self.at = end;
        Some(())
    }

    /// Reads an unsigned LEB128.
    pub(super) fn uleb(&mut self) -> Option<u64> {
        let mut v = 0u64;
        let mut shift = 0u32;
        loop {
            let b = self.u8()?;
            if shift < 64 {
                v |= u64::from(b & 0x7f) << shift;
            }
            shift += 7;
            if b & 0x80 == 0 {
                return Some(v);
            }
            if shift > 128 {
                return None;
            }
        }
    }

    /// Reads a signed LEB128.
    pub(super) fn sleb(&mut self) -> Option<i64> {
        let mut v = 0i64;
        let mut shift = 0u32;
        loop {
            let b = self.u8()?;
            if shift < 64 {
                v |= i64::from(b & 0x7f) << shift;
            }
            shift += 7;
            if b & 0x80 == 0 {
                if shift < 64 && b & 0x40 != 0 {
                    v -= 1i64 << shift;
                }
                return Some(v);
            }
            if shift > 128 {
                return None;
            }
        }
    }

    /// Reads a NUL-terminated string, moving past it whatever its length.
    ///
    /// # Returns
    ///
    /// Its bytes without the NUL, or `None` when no NUL ends it, which leaves
    /// the cursor at the end: every byte was searched.
    pub(super) fn cstr(&mut self) -> Option<&'a [u8]> {
        let rest = self.bytes.get(self.at..)?;
        let len = rest.iter().position(|b| *b == 0);
        self.at += len.map_or(rest.len(), |len| len + 1);
        rest.get(..len?)
    }
}
