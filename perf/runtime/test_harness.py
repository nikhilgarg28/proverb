#!/usr/bin/env python3
"""Negative controls: validation must catch wrong results before and during timing."""
from pathlib import Path
import subprocess
import tempfile
import unittest

class Harness(unittest.TestCase):
    def test_wrong_kernel_cannot_be_reported_as_fast(self):
        harness=Path(__file__).with_name('harness.c')
        for body,want in [('return x + 1;',3),('static unsigned calls; return x + (calls++ >= 4);',4)]:
            with self.subTest(exit=want), tempfile.TemporaryDirectory() as d:
                d=Path(d)
                (d/'bad.c').write_text('#include <stdint.h>\nuint32_t bench(uint32_t x) { '+body+' }\n')
                subprocess.run(['cc','-std=c11','-O3',str(harness),str(d/'bad.c'),'-o',str(d/'bad')],check=True)
                out=subprocess.run([str(d/'bad'),'4','9','9','8','7','6'],capture_output=True)
                self.assertEqual(out.returncode,want)
                self.assertFalse(out.stdout)

if __name__=='__main__':unittest.main()
