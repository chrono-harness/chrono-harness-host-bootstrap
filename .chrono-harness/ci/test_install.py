"""Run the original named CI installation checks against the adjacent installer."""
from hashlib import sha256
from pathlib import Path
import platform
import subprocess
import unittest


class FirstInstall(unittest.TestCase):
    def check_original(self, name):
        directory = Path(__file__).resolve().parent
        assets = {
            ("Darwin", "arm64"): ("macos-aarch64", '8ee6e38f84131cedd72322daa03984e8d151442a8e4f641767d53c20f7ae5b5d'),
            ("Linux", "x86_64"): ("linux-x86_64", '8d43c3507443dd5af89bb6cd01ac1348053713213b2fafe041443c2e1dd2a2ab'),
        }
        platform_name, expected = assets[(platform.system(), platform.machine())]
        driver = directory / "seeds" / ("chrono-test-first-install-" + platform_name)
        if sha256(driver.read_bytes()).hexdigest() != expected:
            raise RuntimeError("Invalid first-install test executable checksum")
        subprocess.run([driver, directory / "install.sh", name], check=True)

    def test_available_manager_and_missing_local_manager(self):
        self.check_original(self._testMethodName)

    def test_two_registered_platforms_and_digest_failure(self):
        self.check_original(self._testMethodName)


if __name__ == "__main__":
    unittest.main()
