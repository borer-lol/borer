"""Local MCP refreshes with a simulated Cargo build and no running server."""

from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from dev import refresh_mcp  # noqa: E402


class Refresh(unittest.TestCase):
    def setUp(self) -> None:
        root = Path(self.enterContext(tempfile.TemporaryDirectory(prefix="mcp refresh ")))
        self.build = root / "target" / "mcpbuild" / "dist"
        self.build.mkdir(parents=True)
        self.installed = root / "target" / "mcp" / "borer.exe"
        self.installed.parent.mkdir()
        self.installed.write_bytes(b"old")
        (self.build / "borer.exe").write_bytes(b"windows")
        self.enterContext(mock.patch.object(refresh_mcp, "ROOT", root))
        self.host = self.enterContext(mock.patch.object(refresh_mcp, "sys", platform="win32"))
        self.command = self.enterContext(mock.patch.object(refresh_mcp.subprocess, "run"))
        self.command.return_value = mock.Mock(returncode=0, stdout="revision")
        self.enterContext(contextlib.redirect_stdout(io.StringIO()))

    def test_builds_only_the_server_and_installs_the_native_executable(self) -> None:
        (self.build / "borer").write_bytes(b"unix")
        for host in ("linux", "darwin", "win32"):
            with self.subTest(host=host):
                self.host.platform = host
                self.assertEqual(refresh_mcp.main(), 0)
                command = self.command.call_args_list[-2].args[0]
                self.assertEqual(command[command.index("-p") + 1], "borer")
                if host == "win32":
                    self.assertEqual(self.installed.read_bytes(), b"windows")
                else:
                    self.assertEqual(self.installed.with_name("borer").read_bytes(), b"unix")
                    self.assertEqual(self.installed.read_bytes(), b"old")

    def test_a_failed_copy_leaves_the_previous_server_in_place(self) -> None:
        with (
            mock.patch.object(refresh_mcp.shutil, "copy2", side_effect=PermissionError),
            self.assertRaises(PermissionError),
        ):
            refresh_mcp.main()
        self.assertEqual(list(self.installed.parent.iterdir()), [self.installed])
        self.assertEqual(self.installed.read_bytes(), b"old")

    def lock_server(self) -> None:
        self.enterContext(
            mock.patch.object(
                os, "replace", wraps=os.replace, side_effect=[PermissionError, mock.DEFAULT]
            )
        )

    def test_windows_refresh_preserves_a_directory_and_stale_slots(self) -> None:
        stale = self.installed.rename(self.installed.with_suffix(".exe.old0"))
        self.installed.mkdir()
        sentinel = self.installed / "sentinel"
        sentinel.write_bytes(b"keep")
        self.lock_server()
        self.assertEqual(refresh_mcp.main(), 1)
        self.assertEqual(sentinel.read_bytes(), b"keep")
        self.assertEqual(stale.read_bytes(), b"old")

    def test_a_locked_windows_server_can_still_be_moved_aside(self) -> None:
        self.lock_server()
        self.assertEqual(refresh_mcp.main(), 0)
        self.assertEqual(self.installed.read_bytes(), b"windows")
        self.assertEqual(self.installed.with_suffix(".exe.old0").read_bytes(), b"old")

    def test_a_failed_rename_restores_the_locked_server(self) -> None:
        self.lock_server()
        with (
            mock.patch.object(os, "rename", wraps=os.rename, side_effect=[OSError, mock.DEFAULT]),
            self.assertRaises(OSError),
        ):
            refresh_mcp.main()
        self.assertEqual(self.installed.read_bytes(), b"old")

    def test_a_concurrent_install_survives_rollback(self) -> None:
        self.lock_server()

        def rename(source: str, dest: Path) -> None:
            if not dest.exists():
                dest.write_bytes(b"concurrent")
            raise FileExistsError(dest)

        with (
            mock.patch.object(os, "rename", side_effect=rename),
            self.assertRaises(FileExistsError),
        ):
            refresh_mcp.main()
        self.assertEqual(self.installed.read_bytes(), b"concurrent")
