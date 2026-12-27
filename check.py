"""Build the 15 source modules in a fresh directory using a prebuilt Lean 4.11 mathlib.
Run python check.py --lean /path/to/lean --mathlib /path/to/mathlib4
With a Lake environment prepared, use lake env python check.py
"""
from pathlib import Path
import os, argparse, tempfile, subprocess, re, hashlib, shutil
ROOT=Path(__file__).resolve().parent
FILES='Objective Smooth Threshold StopGuarantee Advice PrivateStop Radial FreePlane Ramp EdgeStop EdgeFlat Small SmallStop Window BlockStop'.split()
EXPECTED={
    'LC.step',
    'LC.estimate',
    'LC.interp',
    'ObjectiveBridge.model',
    'NormStop.charge',
    'NormStop.growth',
    'NormStop.hit',
    'NormStop.angle',
    'NormStop.segment',
    'NormStop.slope',
    'NormStop.guarantee',
    'NormStop.Advice.increment',
    'NormStop.Advice.hit',
    'NormStop.Advice.coefficient_spec',
    'NormStop.Advice.guarantee',
    'NormStop.PrivateStop.budget',
    'NormStop.PrivateStop.distribution',
    'NormStop.PrivateStop.admissible',
    'NormStop.PrivateStop.Oracle.endpoint',
    'NormStop.PrivateStop.guarantee',
    'Radial.coeff',
    'Radial.Params.bounds',
    'Radial.Params.cost',
    'Radial.Params.spare',
    'Radial.radius',
    'Radial.saturated',
    'Radial.huber_formula',
    'Radial.feasible',
    'Radial.geometry',
    'Radial.stays',
    'Radial.Params.total',
    'Radial.Params.error',
    'Radial.Params.next',
    'Radial.Params.relative',
    'Radial.model',
    'Radial.huber_gradient',
    'Radial.huber_convex',
    'Radial.huber_smooth',
    'Radial.prefixRun',
    'FreePlane.radius',
    'FreePlane.feasible',
    'FreePlane.geometry',
    'FreePlane.Conditions.large_stays',
    'FreePlane.Conditions.large_norm',
    'FreePlane.Conditions.large_error',
    'FreePlane.Conditions.combined',
    'FreePlane.Conditions.relative_frozen',
    'FreePlane.Conditions.charge',
    'FreePlane.increasing',
    'FreePlane.decreasing',
    'FreePlane.log_lower',
    'FreePlane.prefix_charge',
    'Ramp.window',
    'Ramp.baseFormula',
    'Ramp.diagonalFormula',
    'Ramp.secantNonpos',
    'Ramp.reportNonpos',
    'Ramp.reportProduct',
    'Ramp.update',
    'Ramp.terminalHeight',
    'Ramp.finiteStep',
    'Ramp.twoInterior',
    'Ramp.intervalQuadrature',
    'EdgeStop.adjacent',
    'EdgeStop.budget',
    'EdgeStop.distribution',
    'EdgeStop.cut_le',
    'EdgeStop.Oracle.endpoint',
    'EdgeStop.guarantee',
    'EdgeStop.Flat.gradient',
    'EdgeStop.Flat.properties',
    'EdgeStop.Flat.relative',
    'EdgeStop.Flat.path',
    'EdgeStop.Flat.score',
    'EdgeStop.Small.parameters',
    'EdgeStop.Small.recenter',
    'EdgeStop.Small.charge',
    'EdgeStop.Small.range',
    'EdgeStop.Small.mass_eq',
    'EdgeStop.Small.combine',
    'EdgeStop.Small.bound',
    'EdgeStop.Small.guarantee',
    'EdgeStop.Window.increment',
    'EdgeStop.Window.segment',
    'EdgeStop.Window.control',
    'EdgeStop.Window.product',
    'EdgeStop.Window.tail',
    'EdgeStop.Window.geom_eq',
    'EdgeStop.Window.backward',
    'EdgeStop.Window.block_hit',
    'EdgeStop.Window.advice_bound',
    'EdgeStop.Window.blind_bound',
}
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--mathlib',type=Path)
    args=parser.parse_args()
    # Absolute paths keep a Lake environment valid after changing working directory.
    lean=shutil.which(args.lean) or args.lean
    if args.mathlib:
        base=args.mathlib.resolve()/'.lake'
        search=[base/'build/lib']+sorted((base/'packages').glob('*/.lake/build/lib'))
    else:
        search=[Path(x).resolve() for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
    if not search:raise SystemExit('Build mathlib first, then pass --mathlib or use lake env.')
    names=set()
    with tempfile.TemporaryDirectory(prefix='gradient-proof-') as d:
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([d,*map(str,search)]))
        def run(*cmd):
            p=subprocess.run([lean,'-j2',*cmd],env=env,cwd=d,capture_output=True)
            log=(p.stdout+p.stderr).decode('utf8','replace')
            if p.returncode or re.search(r'\b(error|warning):|sorryAx',log):raise RuntimeError(log)
            return log
        version=run('--version').strip()
        if '4.11.0' not in version:raise RuntimeError('Expected Lean 4.11.0, got '+version)
        print(version,flush=True)
        for stem in FILES:
            src=ROOT/'lean'/(stem+'.lean')
            data=src.read_bytes()
            if re.search(r'\b(axiom|sorry|admit|native_decide|unsafe)\b',data.decode('utf8')):
                raise ValueError(src.name)
            (Path(d)/src.name).write_bytes(data)
            log=run('-o',stem+'.olean',src.name)
            print(src.name,hashlib.sha256(data).hexdigest(),flush=True)
            for line in log.splitlines():
                if 'depends on axioms:' not in line:continue
                match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line.strip())
                if not match:raise ValueError(line)
                if not set(match[2].split(', ')).issubset({'propext','Classical.choice','Quot.sound'}):
                    raise ValueError(line)
                names.add(match[1])
                print(line)
        if not EXPECTED<=names:raise ValueError(EXPECTED-names)
        print(f'PASS. {len(FILES)} modules, {len(names)} distinct declarations audited.')
if __name__=='__main__':main()
