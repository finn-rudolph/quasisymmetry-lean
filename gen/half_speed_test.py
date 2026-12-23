"""Half-speed P5 jets for HalfSpeedTest, including the (3,1) wave.

Lean reads the degree-four columns from the checked shape HalfShape.displacement
in FifthShapeHalf.lean, also used in ConicFifthSlots.

From the repository root, run
    python3 gen/half_speed_test.py
"""
from conic_lower import lower, write_jets


if __name__ == '__main__':
    write_jets('half', lower('half'), 'HalfSpeedLowerJets', 'HalfSpeed',
               fourth=('HalfShape.displacement', 'Data.FifthShapeHalf'))
