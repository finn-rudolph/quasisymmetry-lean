"""Reproduce the transverse-kernel calculations in QS/Data and their proof links.

Run with Python, python-flint and sympy. No input Lean files are read.
The mathematical generators write temporary fragments. Here we join each
family in dependency order, giving a module for each calculation.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / 'transverse'
QS = ROOT.parent / 'QS'

# Each fragment appears once. Import paths follow the publication names.
groups = {
    'InvSources': 'InvSource InvSpeed',
    'InvDegreeTwo': 'InvTwo',
    'InvDegreeThree': 'InvThreeShape InvThreeRows',
    'InvDegreeFour': 'InvFourTangent InvFourNormal InvFourArea InvFourPivot InvFourRows',
    'InvCorrections': 'InvQ InvC InvM',
    'InvPole': 'InvPoleC InvPoleM InvPoleCd InvPoleMd InvPoleN',
    'InvPoleLimits': 'InvProjectC InvProjectM InvFinite',
    'InvOrigin': 'InvOriginC InvOriginM InvOriginCd',
    'InvIsotropic': 'InvIsotropicC InvIsotropicM InvIsotropicCd InvIsotropicMd InvIsotropicN',
    'InvScaledJets': 'InvScaleQ InvScale3 InvScale4 InvScale5',
    'InvScaledRows': 'InvScaleC InvScaleM InvScaleCd InvScaleMd InvScaleN',
    'InvSignedForms': 'InvSignedQ InvSignedC InvSignedM InvSignedN',
    'InvSignedLaws': 'InvApplyQ InvApplyC InvApplyM InvApplyN',
    'InvResonance': 'InvInitialQ InvInitialC InvInitialM InvInitialN',
    'InvWeights': 'InvWeightQ2 InvWeightC2 InvWeightC1 InvWeightN1',
    'AlgTaylor': 'AlgFastJets AlgEarly',
    'AlgTaylorJets': 'AlgConvolution AlgTableJets',
    'AlgTaylorSolve': 'AlgSolve AlgResiduals',
    'EndLayers': 'EndLayersQ EndLayersC EndLayersM EndLayersN EndLayersR',
    'EndSignedLayers': 'EndLayersSQ EndLayersSC EndLayersSM EndLayersShiftQ EndLayersShiftC',
    'EndBalance': 'EndMatch EndSpin',
    'EndTilt': 'EndTiltQ EndTiltC EndTiltM EndTiltN',
    'EndFace': 'EndFaceQ EndFaceC EndFaceM',
    'EndMinor': 'EndMinorQ EndMinorC EndMinorM',
    'EndSlowRules': 'EndSlowJets EndSlowPartsQ EndSlowEqQ EndSlowDiff1 EndSlowDiff2 EndSlowDiff3 EndSlowDiff4',
    'EndSlowCubic': 'EndSlowPartsC EndSlowRawC EndSlowEqC',
    'EndSlowQuartic': 'EndSlowPartsM EndSlowRawM EndSlowEqM',
    'EndSlowLimits': 'EndSlowQ EndSlowC EndSlowM',
    'EndCool': 'EndCoolQ EndCoolC EndCoolM EndCoolN',
    'EndTieCoefficients': 'EndTieJets EndTieQ EndTieM EndTieN',
    'EndInterior': 'EndInteriorQ EndInteriorM EndInteriorN',
    'EndMeeting': 'EndMeetingQ EndMeetingC EndMeetingM EndMeetingN',
    'EndMeetingRaw': 'EndMeetingR40 EndMeetingR42',
    'EndSliceTwo': 'EndSliceW20 EndSliceW11 EndSliceW02 EndSliceN20 EndSliceN11 EndSliceN02 EndSliceL11 EndSliceL02 EndSlicef2',
    'EndSliceThree': 'EndSliceW30 EndSliceW21 EndSliceW12 EndSliceW03 EndSliceN30 EndSliceN21 EndSliceN12 EndSliceN03 EndSliceL21 EndSliceL12 EndSliceL03 EndSlicef3',
    'EndSliceFour': 'EndSliceW40 EndSliceW31 EndSliceW22 EndSliceW13 EndSliceW04 EndSliceN40 EndSliceN31 EndSliceN22 EndSliceN13 EndSliceN04 EndSliceL31 EndSliceL22 EndSliceL13 EndSlicef4 EndSliceR40 EndSliceR42',
    'EndFastDefect': 'EndFastJets EndFastQ EndFastN',
    'EndFastSpinRows': 'EndFastC EndFastM',
    'EndForceQ': 'EndForceRawQ EndForceCutQ EndForceRest',
    'EndForceC': 'EndForceRawC EndForceCutC',
    'EndForceM': 'EndForceRawM EndForceCutM',
    'EndForceN': 'EndForceRawN EndForceCutN',
    'EndForceDerivatives': 'EndForceQone EndForceQtwo EndForceQthree EndForceCone EndForceMone',
    'EndForceElimination': 'EndForceFirst EndForceSecond EndForceThird EndForceOther EndForceLast EndForceFinish',
    'EndSeries': 'EndSeriesQ EndSeriesC',
    'EndSecond': 'EndSecondM EndSecondN',
    'EndMixFirst': 'EndMixQ EndMixC',
    'EndMixHigher': 'EndMixM EndMixN',
}
proofs = {
    'InvShape', 'InvFlow', 'InvParams', 'InvSignedLaws',
    'AlgBook', 'AlgLaws', 'AlgMoments', 'AlgContact', 'AlgSignedRows',
    'AlgTableRows', 'AlgJacobian', 'AlgNormal', 'AlgStill', 'AlgJets',
    'EndLayers', 'EndSignedLayers', 'EndForceBound', 'EndForceFinal',
    'EndThirdAlg', 'EndInteriorAlg',
}

# Extract a polynomial or check from a mixed module, leaving the short
# application (and its binder context) in the original proof module.
def applications(parts):
    def extract(name, data, start, stop, context=None, closing='end\n\nend QS.'):
        source = parts[name]
        i = source.index(start)
        j = source.index(stop, i)
        prefix = source[:source.index(context) if context else i]
        suffix = source[source.index(closing, j):]
        parts[data] = prefix + source[i:j].rstrip() + '\n\n' + suffix
        parts[name] = source[:i].replace('module\n',
            'module\n\npublic import QS.Proofs.Transverse'+data+'\n',1) + source[j:]
    extract('AlgLaws','AlgForms','def lawQ','structure Laws')
    extract('AlgBook','AlgResidualPolynomials','def n4','/-- The fourth')
    extract('AlgJacobian','AlgMatrix','abbrev Mat','variable {F')
    extract('AlgTableRows','AlgTaylorRows','set_option maxRecDepth',
            'set_option maxHeartbeats 4000000 in -- assemble',closing='end Rows')
    extract('EndForceBound','EndForceRest','def forceRest','theorem forceBound',closing='end FastSpin')
    extract('EndInteriorAlg','EndInteriorCoefficients','theorem interiorPositive','theorem interiorFalse')
    extract('EndForceFinal','EndForceResidues','set_option maxRecDepth',
            'set_option maxHeartbeats 8000000 in -- reduce',closing='end FastSpin')

    # Inputs of a conditional check have to be available before the Data
    # module. Reopen the same namespace for the check and the application.
    def conditional(name, setup, data, first, before, start, stop, closing):
        s = parts[name]
        a = s.index(first)
        b = s.index(before,a)
        i = s.index(start,b)
        j = s.index(stop,i)
        k = s.index(closing,j)
        parts[setup] = s[:b].rstrip()+'\n\n'+s[k:]
        def after(dep, body):
            return s[:a].replace('module\n','module\n\npublic import QS.Proofs.Transverse'+dep+'\n',1)+s[b:i]+body
        parts[data] = after(setup,s[i:j]+s[k:])
        parts[name] = after(data,s[j:])
        proofs.add(setup)
    conditional('AlgSignedRows','AlgSampleInput','AlgSignedHeads','def inner',
                'variable (b : Sample','set_option maxHeartbeats','theorem Sample.laws','end\n\nend QS.')
    conditional('AlgContact','AlgSize','AlgContactTerms','def radial',
                'variable {v :','theorem fraction','theorem Size.middle ','end\n\nend QS.')
    conditional('AlgStill','AlgFixed','AlgPrincipal','structure Fixed',
                'variable {x t m K r','def test','theorem required','end Fixed')
    for name in ['AlgStill','AlgPrincipal']:
        parts[name] = parts[name].replace('variable {x t m K r',
                                         'namespace Fixed\n\nvariable {x t m K r')
    # The lifted rows use these jets as their hypotheses.
    src = parts['AlgLifted']
    parts['AlgJets'] = src[:src.index('include j')] + src[src.index('end Jets'):]
    parts['AlgLifted'] = (src[:src.index('/-- U is')].replace('module\n',
        'module\n\npublic import QS.Proofs.TransverseAlgJets\n',1)
        + src[src.index('namespace Jets'):src.index('def q (')] + src[src.index('include j'):])

def short_laws(name, bodies):
    """The repeated headers of the row applications share one scope."""
    first = 'theorem Signed.val_' if name == 'InvSignedLaws' else 'theorem vanish_'
    laws = [body[body.index(first):body.rindex('\nend\n')].rstrip() for body in bodies]
    title = {'InvSignedLaws': 'Cancel the common factor on each signed row.',
             'EndLayers': 'Apply the ordinary homogeneous decompositions.',
             'EndSignedLayers': 'Apply the signed homogeneous decompositions.'}
    common = bodies[0][bodies[0].index('namespace QS.'):bodies[0].index(first)]
    return [f'/-! {title[name]} -/\n\n'+common+'\n\n'.join(laws)+'\n\nend\n\nend QS.RankTransverse.V']

def render(parts):
    owner = {part: group for group, items in groups.items() for part in items.split()}
    for part in parts:
        owner.setdefault(part, part)
    assert set(parts) == set(owner), set(owner) - set(parts)
    def location(name):
        return ('Proofs' if name in proofs else 'Data') + '/Transverse' + name + '.lean'
    def remap(mod):
        n = mod.removeprefix('QS.Proofs.Transverse')
        if n not in owner:
            return mod
        return 'QS.' + location(owner[n])[:-5].replace('/', '.')
    for name in sorted(set(owner.values())):
        dest = location(name)
        imports = {}
        bodies = []
        for n in groups.get(name,name).split():
            head, body = parts[n].split('@[expose] public section')
            for mod in re.findall(r'^(?:public )?import (\S+)', head, re.M):
                dep = remap(mod)
                if dep != 'QS.' + dest[:-5].replace('/', '.'):
                    imports[dep] = None
            note = head[head.index('/-!'):].strip()
            bodies.append(note+'\n\n'+body.strip())
        doc = '/-! Generated by `gen/transverse.py`. -/'
        if name in ('InvSignedLaws','EndLayers','EndSignedLayers'):
            bodies = short_laws(name,bodies)
        src = 'module\n\n'+''.join(f'public import {mod}\n' for mod in imports)
        if name in proofs and name not in ('InvShape','InvFlow'):
            src = src.replace('public import Mathlib.Tactic.', 'import Mathlib.Tactic.')
        src += '\n'+doc+'\n\n@[expose] public section\n\n'
        if name not in proofs:
            src += ('-- Elaborate whole jet polynomials and their cofactors.\n'
                    'set_option maxHeartbeats 30000000\n'
                    'set_option maxRecDepth 32768\n\n')
        src += '\n\n'.join(bodies)+'\n'
        yield dest, '\n'.join(line.rstrip() for line in src.splitlines()).rstrip()+'\n'

def generate(folder):
    env = dict(os.environ, TRANSVERSE_OUT=str(folder), PYTHONPATH=str(SOURCES))
    for script in ('gen','reduce','correct','fixed','face','polar','signjets','weighted',
                   'curve/head','curve/contact','curve/at_infinity','curve/early',
                   'curve/late','curve/table','curve/normal','curve/lifted',
                   'curve/quartic','curve/still','ends/rows'):
        subprocess.run([sys.executable,'-B',str(SOURCES/(script+'.py'))],
                       env=env, check=True, stdout=subprocess.DEVNULL)
    return {f.stem.removeprefix('Transverse'):f.read_text()
            for f in folder.glob('Transverse*.lean')}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--out',type=Path,help='write relative to this QS directory')
    mode.add_argument('--check',action='store_true',help='compare with QS (default)')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Python assertions must be enabled')
    with tempfile.TemporaryDirectory() as tmp:
        fragments = generate(Path(tmp))
    applications(fragments)
    stale = []
    for name,src in render(fragments):
        data = src.encode()
        if args.out:
            path = args.out / name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(data)
        elif not (QS/name).is_file() or (QS/name).read_bytes() != data:
            stale.append(name)
        print(hashlib.sha256(data).hexdigest(), name)
    if stale:
        raise SystemExit('Missing or changed files: '+', '.join(stale))

if __name__ == '__main__':
    main()
