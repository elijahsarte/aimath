from pathlib import Path
import argparse
import hashlib
from fractions import Fraction
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOW_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_reported_axiom(name, theorem, registered):
    """Resolve Lean's namespace-relative pretty printing conservatively.

    Exact qualified names are preferred. For shortened names, only accept
    a unique registry entry reachable through the audited theorem's own
    namespace or its ancestors. Never accept arbitrary suffix matches.
    """
    if name in ALLOW_AXIOMS or name in registered:
        return name
    namespace = theorem.split('.')[:-1] if theorem else []
    matches = {'.'.join(namespace[:i] + [name])
               for i in range(1, len(namespace) + 1)} & set(registered)
    return next(iter(matches)) if len(matches) == 1 else None


def check_output(output, registered=()):
    reasons = []
    warnings = {line.strip() for line in output.splitlines()
                if re.search(r'(?i)(?:^|\s)warning:', line)}
    if warnings or re.search(r'(?m)^\s*⚠', output):
        reasons.append(f'compiler/build warnings present ({len(warnings)} distinct warning messages)')
    if re.search(r'(?im)^\s*error:', output):
        reasons.append('compiler/build error reported')
    if re.search(r'\bsorryAx\b|declaration uses [\'`]?sorry\b', output):
        reasons.append('reported admitted proof / sorryAx')
    for m in re.finditer(r'(?m)^([^\n]*?)depends on axioms:\s*\[([^\]]*)\]', output):
        owner = re.search(r"'([^']+)'\s*$", m.group(1))
        theorem = owner.group(1) if owner else None
        names = {v.strip() for v in m.group(2).split(',') if v.strip()}
        unexpected = {name for name in names
                      if resolve_reported_axiom(name, theorem, registered) is None}
        if unexpected:
            reasons.append('unregistered or ambiguous reported axioms (document their mathematical basis): ' + ', '.join(sorted(unexpected)))
    return reasons


def validate_registry(manifest):
    registry = manifest.get('external_axioms', {})
    if not isinstance(registry, dict):
        raise ValueError('external_axioms must be an object')
    for name, data in registry.items():
        if name in ALLOW_AXIOMS or name == 'sorryAx' or not re.fullmatch(r'[A-Za-z_][\w.]*', name):
            raise ValueError('Invalid external axiom name: ' + name)
        if data['kind'] not in {'published_theorem', 'classical_theorem', 'external_exact_certificate', 'research_hypothesis'}:
            raise ValueError('Invalid axiom classification: ' + name)
        if not data['basis'].strip() or not data['scope'].strip():
            raise ValueError('Missing mathematical justification/scope: ' + name)
        if data['file'] not in manifest['sha256'] or not data['file'].endswith('.lean'):
            raise ValueError('External axiom source not hash-registered: ' + name)
        if data['kind'] == 'external_exact_certificate':
            if data.get('checker') not in {'regional_certificate09.py', 'feasible11.py', 'radial15.py', 'radial17.py', 'joint18.py', 'joint_cover19.py', 'wide_cover19.py', 'canonical_cover20.py', 'moment21.py', 'cover21.py', 'envelope22.py', 'cover23.py', 'cover24.py', 'cover25.py', 'cover26.py', 'cover27.py', 'cover28.py', 'cover29.py', 'cover30.py', 'cover31.py', 'cover32.py', 'cover33.py', 'cover34.py', 'cover35.py', 'cover36.py', 'cover37.py', 'cover38.py', 'cover39.py', 'cover40.py', 'cover41.py', 'cover42.py', 'cover43.py', 'cover44.py', 'cover45.py', 'cover46.py', 'replay_radius47.py', 'replay_radius48.py', 'replay_radius49.py', 'replay_radius50.py', 'replay_radius51.py', 'replay_radius52.py', 'replay_radius53.py', 'replay_radius54.py', 'replay_radius56.py', 'replay_radius57.py', 'replay_radius58.py', 'replay_radius59.py'} or data['checker'] not in manifest['sha256']:
                raise ValueError('Exact certificate lacks a supported hash-registered checker: ' + name)
    return registry


def verify_external_certificates(registry):
    # Run each distinct registered exact checker once per successful build.
    checkers = {data['checker'] for data in registry.values() if data['kind'] == 'external_exact_certificate'}
    if checkers and not __debug__:
        raise RuntimeError('Exact checker requires Python assertions enabled')
    for name in sorted(checkers):
        if name == 'regional_certificate09.py':
            from regional_certificate09 import certify
        elif name == 'feasible11.py':
            from feasible11 import certify
        elif name == 'radial15.py':
            from radial15 import certify
        elif name == 'radial17.py':
            from radial17 import certify
        elif name == 'joint18.py':
            from joint18 import certify
        elif name == 'joint_cover19.py':
            from joint_cover19 import certify
        elif name == 'wide_cover19.py':
            from wide_cover19 import certify
        elif name == 'canonical_cover20.py':
            from canonical_cover20 import certify
        elif name == 'moment21.py':
            from moment21 import certify
        elif name == 'cover21.py':
            from cover21 import certify
        elif name == 'envelope22.py':
            from envelope22 import certify
        elif name == 'cover23.py':
            from cover23 import certify
        elif name == 'cover24.py':
            from cover24 import certify
        elif name == 'cover25.py':
            from cover25 import certify
        elif name == 'cover26.py':
            from cover26 import certify
        elif name == 'cover27.py':
            from cover27 import certify
        elif name == 'cover28.py':
            from cover28 import certify
        elif name == 'cover29.py':
            from cover29 import certify
        elif name == 'cover30.py':
            from cover30 import certify
        elif name == 'cover31.py':
            from cover31 import certify
        elif name == 'cover32.py':
            from cover32 import certify
        elif name == 'cover33.py':
            from cover33 import certify
        elif name == 'cover34.py':
            from cover34 import certify
        elif name == 'cover35.py':
            from cover35 import certify
        elif name == 'cover36.py':
            from cover36 import certify
        elif name == 'cover37.py':
            from cover37 import certify
        elif name == 'cover38.py':
            from cover38 import certify
        elif name == 'replay_radius59.py':
            from replay_radius59 import certify
        elif name == 'replay_radius58.py':
            from replay_radius58 import certify
        elif name == 'replay_radius57.py':
            from replay_radius57 import certify
        elif name == 'replay_radius56.py':
            from replay_radius56 import certify
        elif name == 'replay_radius54.py':
            from replay_radius54 import certify
        elif name == 'replay_radius53.py':
            from replay_radius53 import certify
        elif name == 'replay_radius52.py':
            from replay_radius52 import certify
        elif name == 'replay_radius51.py':
            from replay_radius51 import certify
        elif name == 'replay_radius50.py':
            from replay_radius50 import certify
        elif name == 'replay_radius49.py':
            from replay_radius49 import certify
        elif name == 'replay_radius48.py':
            from replay_radius48 import certify
        elif name == 'replay_radius47.py':
            from replay_radius47 import certify
        elif name == 'cover46.py':
            from cover46 import certify
        elif name == 'cover45.py':
            from cover45 import certify
        elif name == 'cover44.py':
            from cover44 import certify
        elif name == 'cover43.py':
            from cover43 import certify
        elif name == 'cover42.py':
            from cover42 import certify
        elif name == 'cover41.py':
            from cover41 import certify
        elif name == 'cover40.py':
            from cover40 import certify
        elif name == 'cover39.py':
            from cover39 import certify
        else:
            raise ValueError('Unrecognized checker: ' + name)
        result = certify()
        print('External exact certificate PASS: ' + name, flush=True)
        print(json.dumps(result, sort_keys=True), flush=True)
    return checkers


def lower28_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower28'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'canonical_boxes20', 'extension_boxes21', 'moment_region_projection21',
                'envelope_projection22', 'extension_boxes23', 'extension_boxes24',
                'extension_boxes25', 'extension_boxes26', 'extension_boxes27',
                'extension_boxes28', 'complete_partition28'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower28' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower29_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower29'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection29', 'moment_projection29', 'partition29'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower29' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower30_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower30'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection30', 'moment_projection30', 'partition30'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower30' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower31_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower31'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection31', 'moment_projection31', 'partition31'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower31' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower32_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower32'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection32', 'moment_projection32', 'partition32'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower32' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower33_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower33'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection33', 'moment_projection33', 'partition33'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower33' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower34_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower34'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection34', 'moment_projection34', 'partition34'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower34' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower35_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower35'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection35', 'moment_projection35', 'partition35'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower35' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower36_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower36'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection36', 'moment_projection36', 'partition36'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower36' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower37_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower37'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection37', 'moment_projection37', 'partition37'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower37' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower38_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower38'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection38', 'moment_projection38', 'partition38'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower38' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower39_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower39'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection39', 'moment_projection39', 'partition39'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower39' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower40_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower40'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection40', 'moment_projection40', 'partition40'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower40' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower41_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower41'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection41', 'moment_projection41', 'partition41'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower41' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower42_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower42'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection42', 'moment_projection42', 'partition42'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower42' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower59_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower59'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection59', 'radius_partition47', 'shifted_projection56', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower59' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower58_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower58'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection58', 'radius_partition47', 'shifted_projection56', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower58' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower57_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower57'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection57', 'radius_partition47', 'shifted_projection56', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower57' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower56_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower56'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection56', 'radius_partition47', 'shifted_projection56', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower56' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower55_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower55'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection55', 'radius_partition47', 'shifted_projection53', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower55' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower54_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower54'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection54', 'radius_partition47', 'shifted_projection53', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower54' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower53_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower53'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection53', 'radius_partition47', 'shifted_projection53', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower53' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower52_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower52'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection52', 'radius_partition47', 'shifted_projection52', 'shifted_simple_fiber52'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower52' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower51_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower51'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection51', 'radius_partition47'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower51' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower50_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower50'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection50', 'radius_partition47'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower50' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower49_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower49'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection49', 'radius_partition47'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower49' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower48_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower48'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection48', 'radius_partition47'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower48' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower47_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower47'
    required = {'canonical_representative20', 'center_from_radius47', 'radial_simple_fiber17',
                'radius_projection47', 'radius_partition47'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower47' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower46_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower46'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection46', 'moment_projection46', 'partition46'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower46' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower45_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower45'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection45', 'moment_projection45', 'partition45'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower45' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower44_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower44'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection44', 'moment_projection44', 'partition44'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower44' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def lower43_audit(output, registry, verified):
    """Promotion needs the named theorem, no research hypotheses, and replayed certificates."""
    theorem = 'BlochFresh.global_lower43'
    required = {'canonical_representative20', 'center_from_joint18', 'radial_simple_fiber17',
                'lp_projection43', 'moment_projection43', 'partition43'}
    required = {'BlochFresh.' + n for n in required}
    for m in re.finditer(r"'BlochFresh\.global_lower43' depends on axioms:\s*\[([^\]]*)\]", output):
        names = {resolve_reported_axiom(n.strip(), theorem, registry) for n in m.group(1).split(',') if n.strip()}
        if names - ALLOW_AXIOMS != required:
            continue
        if all(registry[n]['kind'] in {'classical_theorem','published_theorem','external_exact_certificate'} and
               (registry[n]['kind'] != 'external_exact_certificate' or registry[n]['checker'] in verified) for n in required):
            return True
    return False


def bounds_report(manifest):
    """Return the report for this revision, not a proof inferred from build success.

    Literature endpoints are explicit project metadata. A future independently
    established improvement needs a separate reviewed certificate/report update.
    """
    report = manifest['bounds_report']
    lower, upper = report['literature_lower'], report['literature_upper']
    lo, hi = Fraction(lower['decimal_outward']), Fraction(upper['decimal_outward'])
    # Validate outward rounding of the registered exact lower expression.
    if lower['exact'] != 'sqrt(3)/4 + 0.0153':
        raise ValueError('Unrecognized literature lower formula; update its rounding check')
    x = 4 * (lo - Fraction(153, 10000))
    if not (0 <= x and x*x <= 3 and 0 < lo < hi):
        raise ValueError('Invalid outward literature interval')
    if upper['strict'] is not True or hi != Fraction(471861652113, 10**12):
        raise ValueError('Unrecognized literature upper endpoint; review the source')
    if report['new_unconditional_improvement'] is not None:
        raise ValueError('New global improvement requires a reviewed proof-report integration')
    return '\n'.join([
        '=== BLOCH CONSTANT: GLOBAL BOUNDS ===',
        f"Established literature lower bound: {lower['decimal_outward']}",
        f"Exact literature lower bound: {lower['exact']}",
        f"Established literature upper bound (strict): {upper['decimal_outward']}",
        f"Global interval: {lower['decimal_outward']} <= B < {upper['decimal_outward']}",
        f"Lower source: {lower['source']} ({lower['url']})",
        f"Upper source: {upper['source']} ({upper['url']})",
        'New independently established global improvement in this project: NONE',
        'Literature premises have not been independently discharged in this project.',
    ])


def project_lean_inventory(root):
    """Inventory only the active Lake workspace, not independent nested workspaces."""
    root = Path(root)
    sources = set()
    ignored = []
    if (root / 'BlochFresh.lean').is_file():
        sources.add('BlochFresh.lean')
    for base, dirs, files in os.walk(root / 'BlochFresh', topdown=True, followlinks=False):
        directory = Path(base)
        # A nested project can have its own root module and package directory.
        # Only exclude it with a Lake configuration and toolchain marker.
        if ((directory / 'lakefile.toml').is_file() or (directory / 'lakefile.lean').is_file()) and (directory / 'lean-toolchain').is_file():
            ignored.append(directory.relative_to(root).as_posix() + ' (independent Lake workspace)')
            # The outer project's immediate namespace files must remain visible
            # even if a second workspace was installed into that namespace.
            if directory != root / 'BlochFresh':
                dirs[:] = []
                continue
            dirs[:] = [d for d in dirs if d != 'BlochFresh']
            files = [f for f in files if f not in {'BlochFresh.lean', 'lakefile.lean'}]
        kept = []
        for name in dirs:
            if name == '.lake':
                ignored.append((directory / name).relative_to(root).as_posix() + ' (Lake cache)')
            else:
                kept.append(name)
        dirs[:] = kept
        sources.update((directory / f).relative_to(root).as_posix() for f in files if f.endswith('.lean'))
    return sources, ignored


def positive_threads(value):
    """An explicit override must be a positive integer."""
    try:
        count = int(value)
    except (ValueError, TypeError):
        raise argparse.ArgumentTypeError('build threads must be a positive integer')
    if count < 1:
        raise argparse.ArgumentTypeError('build threads must be a positive integer')
    return count


def build_environment(platform, inherited, threads=None):
    """Limit Windows worker pressure by default; do not mutate parent env."""
    env = dict(inherited)
    if threads is None and platform == 'win32':
        threads = 1
    if threads is not None:
        env['LEAN_NUM_THREADS'] = str(threads)
    return env


def build_plan(expected_lean, serial):
    """Stage independent heavy modules, then verify the entire original graph."""
    targets = ['+' + rel[:-5].replace('/', '.') for rel in sorted(expected_lean)]
    plan = []
    if serial:
        # Separate invocations wait for process exit before loading the other
        # large import closure. Lake still performs dependency trace validation.
        for choices in (('BlochFresh/GreenZeroExtension59.lean', 'BlochFresh/GreenBoundary58.lean', 'BlochFresh/GreenAreaTransport57.lean', 'BlochFresh/GreenMeasurableCore56.lean'),
                        ('BlochFresh/ConditionalShift59.lean', 'BlochFresh/ConditionalShift58.lean', 'BlochFresh/ConditionalShift57.lean', 'BlochFresh/ConditionalShift56.lean')):
            rel = next((r for r in choices if r in expected_lean), None)
            if rel is not None:
                module = rel[:-5].replace('/', '.')
                plan.append(('LOW-MEMORY STAGE: ' + module,
                             ['lake', 'build', '+' + module]))
    plan.append(('INCREMENTAL FULL BUILD (all inventoried modules)',
                 ['lake', 'build', 'BlochFresh', *targets]))
    return plan


def validate_inputs():
    manifest = json.loads((ROOT / 'verification-manifest.json').read_text(encoding='utf-8'))
    print('=== REVISION: ' + manifest['revision'] + ' ===', flush=True)
    try:
        report = bounds_report(manifest)
        registry = validate_registry(manifest)
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
        print('FAIL: invalid bounds report metadata:', exc, flush=True)
        return 1
    expected = manifest['sha256']
    actual_lean, ignored = project_lean_inventory(ROOT)
    for entry in ignored:
        print('Excluded from active source inventory:', entry, flush=True)
    expected_lean = {p for p in expected if p.endswith('.lean')}
    if actual_lean != expected_lean:
        print('FAIL: project module inventory differs from archive:', sorted(actual_lean ^ expected_lean))
        return 1
    for rel, sha in expected.items():
        p = ROOT / rel
        if not p.is_file() or digest(p) != sha:
            print('FAIL: missing or changed source:', rel)
            return 1
    print(f'PASS: {len(expected_lean)} Lean sources match the archive; toolchain and Lake config match.', flush=True)
    declared = set()
    for rel in sorted(expected_lean):
        source = (ROOT / rel).read_text(encoding='utf-8')
        # Conservative text check; the compiler's warnings and audit output are checked separately.
        if re.search(r'\b(?:sorry|admit)\b', source):
            print('FAIL: incomplete proof source:', rel)
            return 1
        for m in re.finditer(r'(?m)^\s*(?:(?:public|private|protected|noncomputable)\s+)*(?:axiom|constant)\s+([\w.]+)', source):
            matches = [name for name, data in registry.items() if data['file'] == rel and
                       (name == m.group(1) or name.rsplit('.', 1)[-1] == m.group(1))]
            if len(matches) != 1:
                print('FAIL: undocumented axiom declaration:', rel, m.group(1))
                return 1
            declared.add(matches[0])
    if declared != set(registry):
        print('FAIL: registry/source declaration mismatch:', sorted(set(registry) ^ declared))
        return 1
    print('=== DOCUMENTED EXTERNAL AXIOMS ===')
    for name, data in sorted(registry.items()):
        print(f"{name} [{data['kind']}]: {data['basis']}; scope: {data['scope']}")
    return manifest, report, registry, expected_lean


def verify_numerical_inputs(registry):
    if not __debug__:
        raise RuntimeError("Exact verification requires Python assertions enabled")
    try:
        verified = verify_external_certificates(registry)
    except Exception as exc:
        print('BUILD GATE: FAIL; external certificate validation failed:', exc, flush=True)
        return 1
    from target_check10 import check as check_targets
    try:
        targets_result = check_targets()
    except Exception as exc:
        print('BUILD GATE: FAIL; target calculation failed:', exc, flush=True)
        return 1
    try:
        from critical_slit12 import check as check_slits
        slit_result = check_slits()
    except Exception as exc:
        print('BUILD GATE: FAIL; critical slit arithmetic failed:', exc, flush=True)
        return 1
    try:
        from research13 import check as check_research13
        result13 = check_research13()
    except Exception as exc:
        print('BUILD GATE: FAIL; revision 13 arithmetic failed:', exc, flush=True)
        return 1
    try:
        from research14 import check as check_research14
        result14 = check_research14()
    except Exception as exc:
        print('BUILD GATE: FAIL; revision 14 arithmetic failed:', exc, flush=True)
        return 1
    try:
        from research15 import check as check_lower15
        from three_shear15 import check as check_upper15
        lower15, upper15 = check_lower15(), check_upper15()
    except Exception as exc:
        print('BUILD GATE: FAIL; revision 15 exact arithmetic failed:', exc, flush=True)
        return 1
    try:
        from fan18 import check as check_fan18
        fan18 = check_fan18()
    except Exception as exc:
        print('BUILD GATE: FAIL; exact fan geometry failed:', exc, flush=True)
        return 1
    try:
        from shear_glue21 import check as check_glue21
        glue21 = check_glue21()
    except Exception as exc:
        print('BUILD GATE: FAIL; exact edge gluing failed:', exc, flush=True)
        return 1
    try:
        from distortion22 import check as check_distortion22
        distortion22 = check_distortion22()
    except Exception as exc:
        print('BUILD GATE: FAIL; exact distortion checks failed:', exc, flush=True)
        return 1
    try:
        from central24 import check as check_central24
        central24 = check_central24()
    except Exception as exc:
        print('BUILD GATE: FAIL; central radius and shear arithmetic failed:', exc, flush=True)
        return 1
    try:
        from puncture25 import check as check_puncture25
        puncture25 = check_puncture25()
    except Exception as exc:
        print('BUILD GATE: FAIL; critical point frontier checks failed:', exc, flush=True)
        return 1
    try:
        from critical26 import check as check_critical26
        critical26 = check_critical26()
    except Exception as exc:
        print('BUILD GATE: FAIL; variable-radius critical checks failed:', exc, flush=True)
        return 1
    try:
        from upper29 import check as check_upper29
        upper29 = check_upper29()
    except Exception as exc:
        print('BUILD GATE: FAIL; revised upper arithmetic failed:', exc, flush=True)
        return 1
    from tensor32 import check as check_tensor32
    from tensor33 import check as check_tensor33
    from tensor52 import check as check_tensor52
    print('Revision 52 exact polar energy and shifted geometry:', json.dumps(check_tensor52(), sort_keys=True), flush=True)
    from slack51 import check as check_slack51
    print('Revision 51 conditional derivative localization and radial ACL arithmetic:', json.dumps(check_slack51(), sort_keys=True), flush=True)
    from tensor50 import check as check_tensor50
    print('Revision 50 exact constrained dual and radial weak integrals:', json.dumps(check_tensor50(), sort_keys=True), flush=True)
    from tensor49 import check as check_tensor49
    print('Revision 49 exact polar support and logarithmic enclosures:', json.dumps(check_tensor49(), sort_keys=True), flush=True)
    from tensor48 import check as check_tensor48
    print('Revision 48 exact reference gradient and annular cutoff:', json.dumps(check_tensor48(), sort_keys=True), flush=True)
    from tensor47 import check as check_tensor47
    print('Revision 47 exact conformal support:', json.dumps(check_tensor47(), sort_keys=True), flush=True)
    from tensor46 import check as check_tensor46
    print('Revision 46 exact supported Green energy:', json.dumps(check_tensor46(), sort_keys=True), flush=True)
    from tensor45 import check as check_tensor45
    print('Revision 45 exact actual correction and inverse energy:', json.dumps(check_tensor45(), sort_keys=True), flush=True)
    from tensor44 import check as check_tensor44
    print('Revision 44 actual derivative transport:', json.dumps(check_tensor44(), sort_keys=True), flush=True)
    from tensor43 import check as check_tensor43
    print('Revision 43 exact Cartesian gradient chain:', json.dumps(check_tensor43(), sort_keys=True), flush=True)
    from tensor42 import check as check_tensor42
    print('Revision 42 exact transported weak subtraction:', json.dumps(check_tensor42(), sort_keys=True), flush=True)
    from tensor41 import check as check_tensor41
    print('Revision 41 exact pairing domination:', json.dumps(check_tensor41(), sort_keys=True), flush=True)
    from tensor40 import check as check_tensor40
    print('Revision 40 exact Euclidean test comparison:', json.dumps(check_tensor40(), sort_keys=True), flush=True)
    from tensor39 import check as check_tensor39
    print('Revision 39 exact weak residual decomposition:', json.dumps(check_tensor39(), sort_keys=True), flush=True)
    from tensor38 import check as check_tensor38
    print('Revision 38 exact weak test error:', json.dumps(check_tensor38(), sort_keys=True), flush=True)
    from tensor37 import check as check_tensor37
    print('Revision 37 exact localized Green energy:', json.dumps(check_tensor37(), sort_keys=True), flush=True)
    from tensor36 import check as check_tensor36
    print('Revision 36 exact Green pullback pairing:', json.dumps(check_tensor36(), sort_keys=True), flush=True)
    from tensor35 import check as check_tensor35
    print('Revision 35 exact Green forcing norm:', json.dumps(check_tensor35(), sort_keys=True), flush=True)
    from tensor34 import check as check_tensor34
    print('Revision 34 exact sharp Green ellipticity:', json.dumps(check_tensor34(), sort_keys=True), flush=True)
    print('Revision 33 exact Green coercivity:', json.dumps(check_tensor33(), sort_keys=True), flush=True)
    print('Revision 32 exact Green tensor invariance:', json.dumps(check_tensor32(), sort_keys=True), flush=True)
    from distortion31 import check as check_distortion31
    print('Revision 31 exact revised distortion:', json.dumps(check_distortion31(), sort_keys=True), flush=True)
    print('Revision 29 conditional shear arithmetic:', json.dumps(upper29, sort_keys=True), flush=True)
    print('Variable-radius critical point exclusions:', json.dumps(critical26, sort_keys=True), flush=True)
    print('Critical point frontier exclusions:', json.dumps(puncture25, sort_keys=True), flush=True)
    print('Central triangle and revised conditional shear:', json.dumps(central24, sort_keys=True), flush=True)
    print('Three-axis uniform distortion:', json.dumps(distortion22, sort_keys=True), flush=True)
    print('Three-axis edge compatibility:', json.dumps(glue21, sort_keys=True), flush=True)
    print('Shared interior ray geometry:', json.dumps(fan18, sort_keys=True), flush=True)
    print('Coefficient/critical-point exclusions:', json.dumps(lower15, sort_keys=True), flush=True)
    print('Three-axis face geometry and scalar candidate:', json.dumps(upper15, sort_keys=True), flush=True)
    print('Rotational energy and weighted puncture arithmetic:', json.dumps(result14, sort_keys=True), flush=True)
    print('Signed shear and puncture arithmetic:', json.dumps(result13, sort_keys=True), flush=True)
    print('Critical-ray necessary conditions (not global lower bounds):', json.dumps(slit_result, sort_keys=True), flush=True)
    return verified, targets_result


def main():
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, 'reconfigure'):
            stream.reconfigure(encoding='utf-8', errors='backslashreplace')
    parser = argparse.ArgumentParser()
    parser.add_argument('--fresh', action='store_true', help='Rebuild local project artifacts only; keep dependency caches')
    parser.add_argument('--build-threads', type=positive_threads,
                        help='Override Lean worker count (Windows default: 1; other platforms inherit environment)')
    args = parser.parse_args()
    build_env = build_environment(sys.platform, os.environ, args.build_threads)
    serial = build_env.get('LEAN_NUM_THREADS') == '1'
    inputs = validate_inputs()
    if inputs == 1:
        return 1
    manifest, report, registry, expected_lean = inputs
    if not shutil.which('lake'):
        print('FAIL: lake not found on PATH; install Lean with elan first.')
        return 1
    if args.fresh:
        path = ROOT / '.lake' / 'build'
        if path.is_symlink() or (hasattr(path, 'is_junction') and path.is_junction()):
            print('FAIL: refusing to remove linked local build directory:', path)
            return 1
        if path.exists():
            shutil.rmtree(path)
        print('Cleared local build artifacts only; dependency packages untouched.', flush=True)
    else:
        print('Incremental mode: existing local and dependency build artifacts preserved.', flush=True)
    print('Build worker setting: LEAN_NUM_THREADS=' + build_env.get('LEAN_NUM_THREADS', '(inherited runtime default)'), flush=True)
    failures = []
    build_logs = []
    def run(label, argv):
        print('\n=== ' + label + ' ===', flush=True)
        try:
            p = subprocess.Popen(argv, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, encoding='utf-8', errors='replace', env=build_env)
            lines = []
            for line in p.stdout:
                lines.append(line)
                print(line, end='', flush=True)
            code = p.wait()
        except OSError as exc:
            print(exc)
            failures.append(label)
            return
        build_logs.append(''.join(lines))
        reasons = check_output(''.join(lines), registry)
        if code or reasons:
            failures.append(label)
        print('EXIT CODE:', code, flush=True)
        for reason in reasons:
            print('AUDIT FAIL:', reason, flush=True)
    run('LEAN VERSION', ['lean', '--version'])
    # One dependency graph for all inventoried sources and the library target.
    # Lake validates the trace and rebuilds stale targets, including dependents.
    # Replayed diagnostics remain visible and are subject to the same audit.
    for label, argv in build_plan(expected_lean, serial):
        if failures:
            break
        run(label, argv)
    if failures:
        print('\nBUILD GATE: FAIL; no numerical tests or new mathematical claims.', flush=True)
        print('Failed targets/checks:', ', '.join(failures))
        return 1
    numerical = verify_numerical_inputs(registry)
    if numerical == 1:
        return 1
    verified, targets_result = numerical
    print('\nBUILD GATE: PASS — all inventoried modules built or validated by Lake with zero warnings and errors; reported axiom audits passed.', flush=True)
    print('Explicit hypotheses and external axiom dependencies retain their recorded scope; build success alone does not certify a new global bound.')
    print('Exact target calculation:', json.dumps(targets_result, sort_keys=True), flush=True)
    promoted59 = lower59_audit('\n'.join(build_logs), registry, verified)
    promoted58 = lower58_audit('\n'.join(build_logs), registry, verified)
    promoted57 = lower57_audit('\n'.join(build_logs), registry, verified)
    promoted56 = lower56_audit('\n'.join(build_logs), registry, verified)
    promoted55 = lower55_audit('\n'.join(build_logs), registry, verified)
    promoted54 = lower54_audit('\n'.join(build_logs), registry, verified)
    promoted53 = lower53_audit('\n'.join(build_logs), registry, verified)
    promoted52 = lower52_audit('\n'.join(build_logs), registry, verified)
    promoted51 = lower51_audit('\n'.join(build_logs), registry, verified)
    promoted50 = lower50_audit('\n'.join(build_logs), registry, verified)
    promoted49 = lower49_audit('\n'.join(build_logs), registry, verified)
    promoted48 = lower48_audit('\n'.join(build_logs), registry, verified)
    promoted47 = lower47_audit('\n'.join(build_logs), registry, verified)
    promoted46 = lower46_audit('\n'.join(build_logs), registry, verified)
    promoted45 = lower45_audit('\n'.join(build_logs), registry, verified)
    promoted44 = lower44_audit('\n'.join(build_logs), registry, verified)
    promoted43 = lower43_audit('\n'.join(build_logs), registry, verified)
    promoted42 = lower42_audit('\n'.join(build_logs), registry, verified)
    promoted41 = lower41_audit('\n'.join(build_logs), registry, verified)
    promoted40 = lower40_audit('\n'.join(build_logs), registry, verified)
    promoted39 = lower39_audit('\n'.join(build_logs), registry, verified)
    promoted38 = lower38_audit('\n'.join(build_logs), registry, verified)
    promoted37 = lower37_audit('\n'.join(build_logs), registry, verified)
    promoted36 = lower36_audit('\n'.join(build_logs), registry, verified)
    promoted35 = lower35_audit('\n'.join(build_logs), registry, verified)
    promoted34 = lower34_audit('\n'.join(build_logs), registry, verified)
    promoted33 = lower33_audit('\n'.join(build_logs), registry, verified)
    promoted32 = lower32_audit('\n'.join(build_logs), registry, verified)
    promoted31 = lower31_audit('\n'.join(build_logs), registry, verified)
    promoted30 = lower30_audit('\n'.join(build_logs), registry, verified)
    promoted29 = lower29_audit('\n'.join(build_logs), registry, verified)
    promoted = lower28_audit('\n'.join(build_logs), registry, verified)
    if promoted59:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44856406 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44856406 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted58:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44856268 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44856268 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted57:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485608 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485608 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted56:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485596 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485596 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted55:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485587 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485587 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted54:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485575 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485575 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted53:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485562 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485562 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted52:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448555 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448555 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted51:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44855148 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44855148 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted50:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44855145 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44855145 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted49:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44855135 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44855135 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted48:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448551 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448551 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted47:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485489 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485489 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted46:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44853825 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44853825 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted45:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44853815 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44853815 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted44:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485376 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485376 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted43:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485372 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485372 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted42:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448535 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448535 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted41:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448525 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448525 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted40:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485152 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485152 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted39:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44851504 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44851504 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted38:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44851428 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44851428 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted37:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44851419 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44851419 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted36:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448513903 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448513903 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted35:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485139 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485139 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted34:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485138 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485138 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted33:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.44851356 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.44851356 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted32:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485135 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485135 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted31:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448512 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448512 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted30:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448510 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448510 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted29:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.4485055 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.4485055 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    elif promoted:
        report = report.replace('Global interval: 0.448312701892 <= B < 0.471861652113',
                                'Global interval (project-derived lower, literature upper): 0.448503 <= B < 0.471861652113')
        report = report.replace('New independently established global improvement in this project: NONE',
                                'New project-derived global lower bound: B >= 0.448503 (Lean deductions + exact external certificates + classical dependencies; not kernel-only).')
    print('\n' + report, flush=True)
    if not promoted and not promoted29 and not promoted30 and not promoted31 and not promoted32 and not promoted33 and not promoted34 and not promoted35 and not promoted36 and not promoted37 and not promoted38 and not promoted39 and not promoted40 and not promoted41 and not promoted42 and not promoted43 and not promoted44 and not promoted45 and not promoted46 and not promoted47 and not promoted48 and not promoted49 and not promoted50 and not promoted51 and not promoted52 and not promoted53 and not promoted54 and not promoted55 and not promoted56 and not promoted57 and not promoted58 and not promoted59:
        print('Revision 28 global lower not promoted: required theorem audit and certificate replay must both be present.', flush=True)
    print('Paper-derived project interval (published theorem dependencies): 0.448312701892 <= B <= 0.471861651863', flush=True)
    print('Not an independently reconstructed proof of the paper inputs; revision 10 upper gain is a scalar refinement only.', flush=True)
    print('Research-derived interval (signed-shear analytic bridge): 0.448312701892 <= B <= 0.471861627206', flush=True)
    print('New upper construction depends on the externally justified analytic bridge in RESEARCH13.md and published q_C/Gamma estimates; Lean checks the deductions, not the bridge itself.', flush=True)
    print('Revision 14 research candidate (new external analytic hypothesis): 0.448312701892 <= B <= 0.471861609104', flush=True)
    print('Candidate only; rotational averaging and the signed-shear analytic construction are not independently kernel-formalized.', flush=True)
    print('Revision 15 research candidate (three-axis analytic hypothesis): 0.448312701892 <= B <= 0.471861575124', flush=True)
    print('Candidate only: exact 27-face and scalar checks do not establish the global analytic bridge.', flush=True)
    print('Revision 16 lower research target (NOT established): sqrt(3)/4 + 0.015303 = 0.448315701892...', flush=True)
    print('Requires fresh 24-sector Arb replay at 0.015303 and review; see lower_replay16.py and RESEARCH16.md.', flush=True)
    print('Revision 17 near-region radius: 0.448507 for |a3| <= 1.6 (external rational certificate and classical winding/minimax).', flush=True)
    print('Revision 17 universal lower target (NOT established): sqrt(3)/4 + 0.01549 = 0.448502701892...', flush=True)
    print('Requires fresh 24-sector replay at 0.01549 and review; see lower_replay17.py and RESEARCH17.md.', flush=True)
    print('Revision 18: nine exact balanced-measure boxes and antipodal boundary; incomplete global angular cover. No new global lower endpoint.', flush=True)
    print('Revision 18: 162 exact shared-ray wedge checks; actual global chart construction and Green normalization remain open.', flush=True)
    print('Revision 19: 93 certified angular cells, 35% of the parameter rectangle; the uncovered region remains open.', flush=True)
    print('Revision 19: raw-map normalization and first-variation reduction; global three-axis analytic construction still conditional.', flush=True)
    print('Revision 20: 361 certified cells (53.33%); 40 redundant cells (16.15%); 69.48% resolved of original angular rectangle. Remaining canonical region not proved.', flush=True)
    print('Revision 20: raw face chart transfer to the holomorphic factor; global three-axis analytic construction still conditional.', flush=True)
    print('Revision 21: coefficient exclusions |a2| <= 0.9 or |a3| <= 1.695; respective regional radii 0.448518 and 0.448507.', flush=True)
    print('Revision 21: 365 LP cells, 44 additional moment cells, 45 redundant cells; 71.10% conservatively resolved. Global lower proof still incomplete.', flush=True)
    print('Revision 21: local shear edge agreement and closed triangle cycles; global deformation and Green estimates remain unproved.', flush=True)
    print('Revision 22: 15 exact affine minorants, nine joint coefficient boxes, moment band |nu2| <= 0.563; 78.95% conservatively resolved. Global lower proof incomplete.', flush=True)
    print('Revision 22: uniform all-face Beltrami modulus <= 0.000164, weak Green scalar reduction; global analytic realization remains conditional.', flush=True)
    print('Revision 23: sharper angular curvature, 49 new LP cells, 83.72% conservatively resolved. Global lower proof incomplete.', flush=True)
    print('Revision 23: signed primitive cancellation and continuous combined map from the constituent primitives; analytic realization and Green comparison remain conditional.', flush=True)
    print('Revision 24: 176 new angular cells; 91.18% conservatively resolved; global proof incomplete.', flush=True)
    print('Revision 24: conditional upper candidate 0.471861567103; larger central disk and exact face checks; global analytic realization remains unproved.', flush=True)
    print('Revision 25: 186 additional angular cells (80 subdivided leaves); 95.23% conservatively resolved; global proof incomplete.', flush=True)
    print('Revision 25: independent critical-point region combined with angular route; central factor derivative and logarithm identities; global analytic realization remains conditional.', flush=True)
    print('Revision 26: 280 additional angular leaves; 98.50% conservatively resolved; global lower proof incomplete.', flush=True)
    print('Revision 26: five variable-radius critical covers and integral-level Green comparison; global upper analytic realization remains conditional.', flush=True)
    print('Revision 27: 66 additional angular leaves; 99.35% conservatively resolved, 86 leaves remain; global lower proof incomplete.', flush=True)
    print('Revision 27: individually weighted critical-point product and integral trial-energy bound; global upper construction and quantitative trial residual remain open.', flush=True)
    print('Revision 28: full closed angular partition; candidate lower 0.448503; promotion requires named global theorem audit and exact certificate replay.', flush=True)
    print('Revision 28: Green tensor positivity and trial-energy construction; global upper analytic realization remains conditional.', flush=True)
    print('Revision 29: stronger closed cover, lower candidate 0.4485055; promotion requires named audit and exact replay.', flush=True)
    print('Revision 29: conditional upper candidate 0.471861565876; regular chart secant criterion and revised central disk, still requires global analytic realization.', flush=True)
    print('Revision 30: antipodal even projection plus odd-moment bound; complete closed cover at 0.448510, promotion requires named audit and exact replay.', flush=True)
    print('Revision 30: central local factor derivative and tensor weak forcing trial estimate; global factorization and weak identities still conditional.', flush=True)
    print('Revision 31: sharper odd coefficient tail, complete closed cover at 0.448512; promotion requires named audit and exact replay.', flush=True)
    print('Revision 59: targeted dual search at 0.44856406 and continuous zero extension of regularized Green correction.', flush=True)
    print('Revision 58: 27 additional conditional duals and uniform scalar Green boundary control at 0.44856268.', flush=True)
    print('Revision 57: 32 additional conditional angular duals; complete replay at 0.4485608; nonnegative area transport implies finite Jacobian mass, signed transport and correction/test energy.', flush=True)
    print('Revision 56: retuned antipodal threshold, 32 targeted duals and complete replay at 0.4485596; measurable actual Green fields and analytic factor core.', flush=True)
    print('Revision 55: stronger exact target 0.4485587 checked jointly with revision 54; analytic core correction energy.', flush=True)
    print('Revision 54: additional conditional angular duals at 0.4485575; named audit required.', flush=True)
    print('Revision 54: correction energy from bounded core gradient, outer radial separation and finite Jacobian mass.', flush=True)
    print('Revision 53: retuned antipodal threshold and complete conditional cover at 0.4485562; named audit required.', flush=True)
    print('Revision 53: absolute polar mass and actual composed Green reference correction; factor regularity still open.', flush=True)
    print('Revision 52: conditional shifted source disk and complementary angular cover at 0.448555; named audit required.', flush=True)
    print('Revision 52: polar energy mass and reference pairing integrability; actual factor regularity and global deformation remain open.', flush=True)
    print('Revision 51: exact blended duals and additional rechecks; complete replay at 0.44855148; named audit required.', flush=True)
    print('Revision 51: conditional near-extremal derivative localization and radial ACL weak identity; actual factor regularity and area remain open.', flush=True)
    print('Revision 50: coefficient-box/Parseval majorants, 34 improved records and 13 local subdivisions, full replay at 0.44855145; named audit required.', flush=True)
    print('Revision 50: reference Green weak equation for C1 boundary-zero tests; composed QC test regularity, area and global construction remain open.', flush=True)
    print('Revision 49: finer antipodal dual, 53 strengthened records, full replay at 0.44855135; named audit required.', flush=True)
    print('Revision 49: actual polar reference mass and core cancellation; global construction, weak identities and Sobolev obligations remain open.', flush=True)
    print('Revision 48: same-radius moment curvature and 22 improved duals, complete replay at 0.448551; named audit required.', flush=True)
    print('Revision 48: explicit logarithmic reference gradient and integrable annular cutoff; core, polar integral, Sobolev and global construction remain open.', flush=True)
    print('Revision 47: full direct angular cover at common radius .590; candidate lower 0.4485489, named audit required.', flush=True)
    print('Revision 47: raw antilinear derivative support and localized Green weight; area, Sobolev and global construction remain open.', flush=True)
    print('Revision 46: joint parity Parseval, Bernstein interpolation and refined direct cover at 0.44853825; named audit required.', flush=True)
    print('Revision 46: localized reference energy and actual pairing integrability; area, Sobolev and global construction remain open.', flush=True)
    print('Revision 45: all former high-moment cells directly certified, constrained Parseval curvature and full replay at 0.44853815; named audit required.', flush=True)
    print('Revision 45: actual scalar correction derivative, transported test integrability and weak subtraction; area, Sobolev and global construction remain open.', flush=True)
    print('Revision 44: paired odd-only dual redistribution and three refined cells; complete replay at 0.4485376; named audit required.', flush=True)
    print('Revision 44: actual derivative transport and a.e. correction split; area formula, weak gradient identification and global construction remain open.', flush=True)
    print('Revision 43: local fine-grid antipodal dual and boundary-specific curvature; complete replay at 0.4485372; named audit required.', flush=True)
    print('Revision 43: actual scalar gradient chain at differentiability points; area formula, Sobolev regularity and global construction remain open.', flush=True)
    print('Revision 42: directional fine-grid duals and local odd moments; complete replay at 0.448535; named audit required.', flush=True)
    print('Revision 42: actual factor-chart weak transport and test energy; area formula, chain rule and global deformation remain open.', flush=True)
    print('Revision 41: fine-grid antipodal dual and tightened moment bands; complete replay at 0.448525; named audit required.', flush=True)
    print('Revision 41: integrability from energy domination; actual Sobolev approximants and global construction remain open.', flush=True)
    print('Revision 40: four remaining weak cells bisected; complete replay at 0.4485152; named audit required.', flush=True)
    print('Revision 40: Euclidean test density implies weighted Green self-test; actual Sobolev approximants and global construction remain open.', flush=True)
    print('Revision 39: Parseval odd-moment bound and 19 bisected cells; complete replay at 0.44851504; named audit required.', flush=True)
    print('Revision 39: concrete test residual decomposition and weighted self-test from arbitrarily small energy errors; actual density and global construction remain open.', flush=True)
    print('Revision 38: bisected weakest LP cell, complete exact replay at 0.44851428; named audit required.', flush=True)
    print('Revision 38: mixed and weighted forcing Cauchy bounds and quantitative weak test residual; actual density and global construction remain open.', flush=True)
    print('Revision 37: exact complex modulus residuals and antipodal endpoints, complete replay at 0.44851419; named audit required.', flush=True)
    print('Revision 37: weighted and localized Green energy; actual weak equation, trace and global deformation remain open.', flush=True)
    print('Revision 36: exact tighter-margin replay at 0.448513903; partial 0.4485140 frontier is NOT a global bound.', flush=True)
    print('Revision 36: raw tensor Dirichlet pullback, weak subtraction and limiting tests; area formula, test density and global deformation remain open.', flush=True)
    print('Revision 35: adaptive closed cover at 0.4485139; named audit and exact replay required.', flush=True)
    print('Revision 35: inverse tensor forcing norm and weak self-test energy bound; actual weak equation and global construction remain open.', flush=True)
    print('Revision 34: 10 new exact corner duals, full closed cover at 0.4485138; named audit required.', flush=True)
    print('Revision 34: sharp two-sided actual Green ellipticity; weak equations and raw construction remain open.', flush=True)
    print('Revision 33: tighter low-moment cap and complete exact replay at 0.44851356; named audit required.', flush=True)
    print('Revision 33: actual factor tensor positivity, trace coercivity and trial inequality; weak Green equations and raw face construction remain open.', flush=True)
    print('Revision 32: complete selective refinement at 0.4485135; named audit and exact replay required.', flush=True)
    print('Revision 32: local Lipschitz closure and actual factor tensor identity; weak Green equations and raw face construction still open.', flush=True)
    print('Revision 31: classical Stoilow factor existence, finite-chain secant gluing, face distortion and raw cap transfer; global raw map and weak identities still conditional.', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
