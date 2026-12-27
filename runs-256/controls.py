"""Deliberately corrupt held data in memory and require the affected check to fail."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
import check

if not __debug__:
    raise RuntimeError('Enable assertions')


def reject(label,test):
    try:
        with redirect_stdout(StringIO()):
            test()
    except AssertionError:
        print('Rejected',label)
        return
    raise RuntimeError('Accepted '+label)


def main():
    root = check.root
    run = check.run
    tex = (root/'runs.tex').read_text()
    arithmetic = (check.code/'lift.txt').read_text()
    lean = (root/'lean'/'Runs.lean').read_text()
    cuts = (root/'lean'/'Cuts.lean').read_text()
    check.tables()
    params = check.profiles()
    check.manuscript(tex,arithmetic,params)
    for label,old,new in [
        ('stale headline',r'\newcommand{\runfloor}{256}',r'\newcommand{\runfloor}{257}'),
        ('overstated gap','63.677546','64.677546'),
        ('initial split','188 & 9529 & 94 & 96 & 98','188 & 9529 & 94 & 96 & 99'),
        ('high interval split','204 & 1469 & 110 & 112 & 114 & 120 & 120 & 120 & 120 & 124',
                               '204 & 1469 & 110 & 112 & 114 & 120 & 120 & 120 & 120 & 123'),
        ('high offset','200 & 1 & $-19$','200 & 1 & $-18$'),
        ('lifted row','27111132 & 21812768','27111132 & 21812769'),
        ('relaxed result',r'218\,999\,542\,163\,592\,770\,922',r'218\,999\,542\,163\,592\,770\,923'),
        ('hypothetical visits',r'58\,439\,895\,362',r'58\,439\,895\,361'),
        ('replacement parameter','234 & 87 & --- & --- & 56','234 & 87 & --- & --- & 55'),
        ('traversal count','21,491,919,266','21,491,919,265'),
        ('stopping cost',r'107\,638\,739\,401',r'107\,638\,739\,400')]:
        assert tex.count(old)==1, label
        reject(label,lambda:check.manuscript(tex.replace(old,new),arithmetic,params))
    reject('wrong arc cap',lambda:check.inputs.check(lean.replace('Anchor 13 233 93 205570218761067250216',
                                                                  'Anchor 13 233 93 205570218761067250217')))
    reject('wrong opening list',lambda:check.inputs.check_heights(
        cuts.replace('def prefix74 : List Nat := [77','def prefix74 : List Nat := [76')))
    data = (check.code/'ordered_cuts.rows').read_bytes().splitlines(keepends=True)
    reject('gap in type 1 coverage',lambda:check.single.readparts(b''.join(data[:7]+data[8:])))
    data = (check.code/'ordered_cuts.mix').read_bytes().splitlines(keepends=True)
    reject('duplicate type 4 block',lambda:check.double.mixed(b''.join(data[:5]+data[4:])))
    data = (check.code/'lift.mix').read_bytes().splitlines(keepends=True)
    reject('lifted row on the unmodified checker',lambda:check.double.mixed(b''.join(data)))
    reject('missing block in a lifted row',lambda:check.double.mixed(b''.join(data[1:]),lifted=True))
    h = run.cuts(check.shifts)
    original = run.here
    name = 'ordered_cuts.prefix'
    prefix = (original/name).read_text()
    with TemporaryDirectory() as work:
        run.here = Path(work)
        try:
            for label,old,new in [('nonzero survivor','survived 0','survived 1'),
                                  ('bounded search claimed complete','LIMIT 100000001','survived 0')]:
                assert old in prefix
                (run.here/name).write_text(prefix.replace(old,new,1))
                reject(label,lambda:run.prefix(h))
        finally:
            run.here = original


if __name__=='__main__':
    main()
