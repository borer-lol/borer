"""Tests of release archive extraction in scripts/dev/packages.py."""

from __future__ import annotations

import hashlib
import io
import sys
import tarfile
import tempfile
import unittest
from functools import partial
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from dev import packages  # noqa: E402


class Unpack(unittest.TestCase):
    """Release archives unpack in one pass, keeping the last file per base name."""

    def test_tar_gz_needs_no_rewind(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "release.tar.gz"
            with tarfile.open(path, "w:gz") as archive:
                directory = tarfile.TarInfo("release")
                directory.type = tarfile.DIRTYPE
                archive.addfile(directory)
                for name, data in [("borer", b"old"), ("README.md", b"text"), ("borer", b"new")]:
                    member = tarfile.TarInfo(f"release/{name}")
                    member.size = len(data)
                    archive.addfile(member, io.BytesIO(data))
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            with mock.patch.object(tarfile, "open", partial(tarfile.open, mode="r|gz")):
                files = packages.unpack(path.parent, path.name, digest)
            self.assertEqual(files, {"borer": b"new", "README.md": b"text"})


if __name__ == "__main__":
    unittest.main()
