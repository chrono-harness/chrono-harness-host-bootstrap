"""Run the original named CI installation checks against the adjacent installer."""
from pathlib import Path
import platform
import subprocess
import unittest


class FirstInstall(unittest.TestCase):
    def check_original(self, name):
        directory = Path(__file__).resolve().parent
        asset = {("Darwin", "arm64"): "macos-aarch64",
                 ("Linux", "x86_64"): "linux-x86_64"}[(platform.system(), platform.machine())]
        subprocess.run([directory / "seeds" / ("chrono-test-first-install-" + asset),
                        directory / "install.sh", name], check=True)

    def test_available_manager_and_missing_local_manager(self):
        self.check_original(self._testMethodName)

    def test_two_registered_platforms_and_digest_failure(self):
        self.check_original(self._testMethodName)


if __name__ == "__main__":
    unittest.main()
