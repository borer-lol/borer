"""Source discovery for the comment, size and path checks."""

from __future__ import annotations

import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from check import strip_comments  # noqa: E402


class RustSources(unittest.TestCase):
    def test_only_top_level_app_builds_are_pruned_before_descent(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            kept = [
                root / "crates/target/lib.rs",
                root / "app/ui/src/target/main.rs",
                root / "app/build.rs",
                root / "tests/loader/main.rs",
            ]
            builds = [root / "app/target", root / "app/target-live"]
            for path in [*kept, root / "app/info.txt", *(d / "out/generated.rs" for d in builds)]:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.touch()
            with (
                mock.patch.object(strip_comments, "ROOT", root),
                mock.patch("os.scandir", wraps=os.scandir) as scan,
            ):
                self.assertEqual(strip_comments.rust_sources(), sorted(kept))
            visited = {Path(call.args[0]) for call in scan.call_args_list}
            self.assertIn(root / "app/ui", visited)
            self.assertTrue(visited.isdisjoint(builds))


if __name__ == "__main__":
    unittest.main()
