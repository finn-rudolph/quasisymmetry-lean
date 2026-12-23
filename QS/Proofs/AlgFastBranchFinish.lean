module

public import QS.Proofs.AlgFastBranchPrincipal
public import QS.Proofs.AlgFastBranchSelection

/-! From a generic norm pole to the fast frame. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure

noncomputable section

theorem construct {d : PressureData} {J : Set ℝ} {s : ℝ} (h : Chart d J s)
    (hv : PoleBound (residual d s)) (hG : (polar h).G ∉ alg (polar h).k) :
    HasFrame d s := by
  have p := principal h hv
  obtain ⟨v⟩ := Place.exists_over hG
  obtain ⟨u,hd⟩ := p v
  obtain ⟨χ,hχ⟩ := Signed.star hd
  exact Signed.select (p.surface hG) hv hχ

end

end QS.ParticularAlg.Fast.Branch
