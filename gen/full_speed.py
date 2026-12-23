"""Generate the lower P5 rows of FullSpeedTest from the conic recurrence.

From the repository root, run
    python3 gen/full_speed.py
"""
from conic_lower import lower, write_jets


if __name__ == '__main__':
    write_jets('full', lower('full'), 'FullSpeedLowerJets', 'FullSpeed')
