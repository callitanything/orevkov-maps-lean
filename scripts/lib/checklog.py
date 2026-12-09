"""Pass/fail lines for the checks in this directory.

    check = Checks()
    check("det JF is the constant -2", det == -2)     # prints "OK   det JF ..." or "FAIL det JF ..."
    ...
    return check.summary()                            # "all checks passed" -> 0, or "n check(s) failed" -> 1

The default marks are the ones new checks should use. Some older checks print other marks
("  [ok]", "[ok]  "); they pass them in, so that their output stays as it was recorded.

Imported like exactpoly.py, from a script in scripts/:

    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    from lib.checklog import ...
"""

from __future__ import annotations


class Checks:
    def __init__(self, ok: str = "OK  ", fail: str = "FAIL", stop: bool = False) -> None:
        """`ok` and `fail` are printed before the label, with one space between.
        With stop=True the first failure ends the program with exit code 1."""
        self.ok, self.fail, self.stop = ok, fail, stop
        self.failures: list[str] = []

    def __call__(self, label: str, ok: bool) -> bool:
        print(f"{self.ok if ok else self.fail} {label}")
        if not ok:
            self.failures.append(label)
            if self.stop:
                raise SystemExit(1)
        return ok

    def record(self, label: str) -> None:
        """Count a failure without printing a line; summary() includes it."""
        self.failures.append(label)

    def exit_code(self) -> int:
        return 1 if self.failures else 0

    def summary(self) -> int:
        """Print the closing line and return the exit code."""
        if self.failures:
            print(f"{len(self.failures)} check(s) failed")
        else:
            print("all checks passed")
        return self.exit_code()
