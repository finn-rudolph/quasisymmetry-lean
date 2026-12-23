module

public import QS.Lib.LargeTiltEndpointRows

/-!
Direct kernel substitution into all the Euler equations and the pressure
row, with no imported coefficient data. See Endpoint.Arc.vanish for
transfer to the solution and Endpoint.Rows for the guard polynomials.
-/

public section

namespace QS.LargeTilt.Endpoint.Rows

set_option maxRecDepth 65536 in
-- Substitute the general four-slot jet through order ten.
set_option maxHeartbeats 1000000000 in
theorem first_checked : firstTest = true := by decide +kernel

set_option maxRecDepth 65536 in
-- With A zero substitute the three-slot jet through order eighteen.
set_option maxHeartbeats 1000000000 in
theorem last_checked : lastTest = true := by decide +kernel

end QS.LargeTilt.Endpoint.Rows
