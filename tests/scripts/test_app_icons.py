"""Icon generation shares work within one invocation across all three formats."""

from __future__ import annotations

import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))

from dev import app_icons  # noqa: E402


class Icons(unittest.TestCase):
    def generate(self, assets: str = "assets") -> dict[str, bytes]:
        with (
            tempfile.TemporaryDirectory() as tmp,
            mock.patch.object(app_icons, "OUT", Path(tmp)),
            mock.patch.object(sys, "argv", ["app_icons.py", assets]),
        ):
            app_icons.main()
            return {p.name: p.read_bytes() for p in Path(tmp).iterdir()}

    def test_each_size_is_resized_and_encoded_at_most_once(self) -> None:
        resized = []
        encoded = []

        def frame(size: int):
            def resize(dims, resampling):
                resized.append(dims[0])
                return frame(dims[0])

            def save(dest, kind=None, **options):
                if kind == "PNG":
                    self.assertTrue(options["optimize"])
                    encoded.append(size)
                    dest.write(str(size).encode())
                else:
                    sizes = [f.size[0] for f in options["append_images"]] + [size]
                    self.assertEqual(sizes, list(app_icons.ICO_SIZES))

            image = mock.Mock(size=(size, size), resize=resize, save=save)
            image.convert.return_value = image
            return image

        pil = mock.Mock()
        pil.Image.open.side_effect = lambda p: frame(int(p.stem.split("-")[-1]))
        with mock.patch.dict(sys.modules, {"PIL": pil}):
            outputs = self.generate()
        self.assertCountEqual(resized, [20, 24, 40, 48, 64, 96, 128, 256, 512])
        self.assertCountEqual(encoded, [16, 32, 48, 64, 128, 256, 512])
        for size in app_icons.PNG_SIZES:
            self.assertEqual(outputs[f"{size}.png"], str(size).encode())

    @unittest.skipUnless(importlib.util.find_spec("PIL"), "Pillow is optional for script tests")
    def test_sharing_frames_preserves_every_output_byte(self) -> None:
        from PIL import Image

        with tempfile.TemporaryDirectory() as assets:
            for size in (16, 32, 512, 1024):
                name = "logo/icon" if size == 1024 else "favicon/favicon"
                path = Path(assets) / f"{name}-{size}.png"
                path.parent.mkdir(exist_ok=True)
                Image.linear_gradient("L").resize((size, size)).save(path)
            with mock.patch.object(app_icons, "cache", lambda function: function):
                separate = self.generate(assets)
            self.assertEqual(self.generate(assets), separate)
