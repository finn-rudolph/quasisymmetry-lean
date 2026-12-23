# Generating the tables

Lean checks the table entries against the equations used in the
[proof](../PROOF.md#where-the-large-calculations-enter). No Python program
runs during the Lean build.

Run the linked scripts from the repository root with `python3 gen/<script>.py`
and the arguments shown below. They were tested with Python 3.12, SymPy 1.14.0
and python-flint 0.9.0. Keep assertions enabled.

~~~sh
python3 gen/transverse.py --check
python3 gen/pressure_input_tables.py --check --emit
~~~

The first command compares 117 files without writing to the repository.
The second checks the pressure identities and **overwrites three tables**.
Use a disposable copy for the writing commands in the index. Keep the
supplied Lean files in place. The pressure calculations read the `RowLift`
polynomials and the pivot calculations read conversion tables and fifth-order
coefficients.

## Index

The linked writers reproduce 149 of the 202 modules in [QS/Data](../QS/Data/)
and 24 modules in [QS/Proofs](../QS/Proofs/). The last rows identify the
original writers of the other tables. These scripts are absent, mostly
because they use symbolic calculations outside this package. All inputs to
the Lean proof are included. Names omit `.lean` and braces list alternative
endings.

| Script and arguments for writing | Modules in QS/Data unless indicated |
|---|---|
| [pressure_input_tables.py](pressure_input_tables.py) `--emit` | `PressureInputRow3Data`, `PressureInputRow3Data{W,X}` |
| [pressure_quartic_tables.py](pressure_quartic_tables.py) `--emit` | `PressureQuarticData{A,B,Wv,S,E}` |
| [pressure_quartic_keys.py](pressure_quartic_keys.py) `--emit` | `PressureQuarticKeyData{X,P,M}` |
| [place_projection.py](place_projection.py) `--emit` | `PlaceProjection` |
| [clock_disk_input.py](clock_disk_input.py) `--emit` | `ClockDiskInputRow42` |
| [clock_disk_q4.py](clock_disk_q4.py) `--emit` | `ClockDiskInputRowQ4` |
| [clock_rational_projection.py](clock_rational_projection.py) | `ClockRationalProjection{Windows,WindowChecks}` |
| [clock_rational_scalar.py](clock_rational_scalar.py) | `ClockRationalProjection{Complex,ComplexCheck}` |
| [clock_rational_real.py](clock_rational_real.py) | `ClockRationalProjection{Real,RealCheck}` |
| [quartic_fixed.py](quartic_fixed.py) | `QuarticRigidityJet{Q2,C32}` |
| [quartic_circle.py](quartic_circle.py) | `QuarticRigidityCircleCert` |
| [quartic_flow.py](quartic_flow.py) | `QuarticRigidityFlow` and [QuarticRigidityEliminate](../QS/Proofs/QuarticRigidityEliminate.lean) in QS/Proofs |
| [quartic_pole.py](quartic_pole.py) | `QuarticRigidityEdges` |
| [quartic_bound.py](quartic_bound.py) | `QuarticRigidityBound{Q3,Q4,Sum}` |
| [conic_shapes.py](conic_shapes.py) | `FifthShape{Full,Half}` |
| [conic_lower.py](conic_lower.py) | `ThirdSpeedLowerJets` |
| [conic_pivots.py](conic_pivots.py) | `ThirdSpeedPivots` |
| [full_speed.py](full_speed.py) | `FullSpeedLowerJets` |
| [full_speed_pivots.py](full_speed_pivots.py) | `FullSpeedPivots` |
| [half_speed_test.py](half_speed_test.py) | `HalfSpeedLowerJets` |
| [half_speed_pivots.py](half_speed_pivots.py) | `HalfSpeedPivots` |
| [fifth_bridge.py](fifth_bridge.py) | `FifthBridge{Full,Half}`, `FifthScalars{Full,Half}` |
| [rank_mixed_rows.py](rank_mixed_rows.py) `--emit` | `RankMixedRowData`. Use `--check` for the row identities and pivots. |
| [rank_mixed_disk.py](rank_mixed_disk.py) | `RankRowsSources`, `RankMixed{Cubic,Initial,Quartic}` |
| [rank_mixed_face.py](rank_mixed_face.py) | `MixedArcFace` |
| [rank_mixed_orders.py](rank_mixed_orders.py) | `MixedArc{CurveRows,Weights,Orders}` |
| [rank_mixed_projection.py](rank_mixed_projection.py) | `MixedArc{Pullback,Compatibility,AngularJets,Obstruction0,Obstruction1,Obstruction2}` |
| [transverse.py](transverse.py) `--out QS` | All 94 `Transverse*` data modules and 23 proof modules in the script's `proofs` set. See the [transverse calculations](transverse/README.md). |
| **Original writer, absent here** | **Tables supplied as Lean source** |
| `rowlift_cert.py` | All 14 `RowLift*` tables. [rowlift_laurent.py](rowlift_laurent.py) implements the Laurent shifts given the rows and multipliers. |
| `alg_star.py`, `alg_star_axes.py`, `alg_star_mixed.py` | `AlgStarInputs`, `AlgStarAxes`, `AlgStarMixed` |
| `large_tilt_series.py` | `LargeTiltSeries` |
| `place_affine.py`, `place_spin_lift.py` | `PlaceAffine`, `PlaceSpinLift` |
| `place_mixture_end.py`, `place_mixture_half.py`, `place_mixture_linear.py` | `PlaceMixtureEnd{0,1,2}`, `PlaceMixtureHalf{Fast,Left,Right}`, `PlaceMixtureLinear{Left,Right}` |
| `clock_profile.py`, `clock_profile_shared.py`, `clock_profile_steps.py` | `ClockProfileLeading`, `ClockProfileShared`, `ClockProfileSteps` |
| `clock_sylvester.py` | `ClockSylvesterTests` |
| `clock_quadratic_example.py`, `quartic_example.py` | `ClockQuadraticExample`, `QuarticExample` |
| `conic_fifth.py` | [ConicFifthValues](../QS/Defs/ConicFifthValues.lean) in QS/Defs |
| `fifth_kinematics.py` | `FifthKinematics{1,2}` |
| `fifth_projection.py` | `Fifth{Actual,Entries,Inputs1,Inputs2,Slots1,Slots2,Stencil,SumB,SumH,SumL}` |
| `projected_cert.py` | `FullSpeedTestCert`, `HalfSpeedTestCert`, `ThirdSpeedExclusionCert` |
| `projected_convert.py`, `projected_half_convert.py`, `projected_third_convert.py` | `FullSpeedTestConvert`, `HalfSpeedTestConvert`, `ThirdSpeedExclusionConvert` |
| `projected_pole.py` | `FullSpeedTestPole` |

Some headers name the shared function's source file. The full-speed and
half-speed lower jets use `conic_lower.py`. The real and complex rational
projections use `clock_rational_projection.py`. Several quartic scripts
also regenerate the two jets written by `quartic_fixed.py`.

The half-speed and type $4/3$ conversions used `projected_bivar.py`.
Other Lean files record
writers that are also absent, including [signed weights](../QS/Lib/ParticularAlgBandC.lean)
(`regroup.py`), [slopes](../QS/Lib/ParticularAlgSlopeData.lean) (`slopes.py`),
[exceptional directions](../QS/Proofs/AlgSignedLimitRoots.lean) (`certify.py`),
[moment equations](../QS/Proofs/MomentFieldState.lean) (`state_lean.py`) and
[slice jets](../QS/Proofs/RankMixedFourSliceJets.lean) (`jetgen.py` with
the model `rowcheck.py`).
