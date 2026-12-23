module

public import QS.Statements.RankOneCircle_witness
public import QS.Proofs.RankOneCircleWitnessCore
public import QS.Proofs.RankOneCircleWitnessCover
import QS.Proofs.RankOneDisk_witness

/-! Both unit examples of `RankOneDisk`, and the corresponding negative signatures
in physical coordinates. The reflected examples admit the same disks. -/

namespace QS.RankOneCircleWitness

open FillingExample

/-- Stronger form of the doubled control, retaining the given disk and its rows. -/
public theorem reflected {Ψ : E3 → ℝ} {n : E3 → E3} {p₀ : ℝ} {d : RankOne.Disk}
    (h : UnitControl Ψ n p₀ d) :
    let B := push (rankOneField Ψ)
    let p := scaled 4 (fun x => p₀ - Ψ x)
    let s := Ψ ∘ dilate.symm
    let Ψ' := scaled (-8) Ψ
    let G := dilate '' Γ
    ∃ (W : Set E3) (b : ℝ), 0 < b ∧ (∀ x ∈ W, 0 < q x) ∧
      IsAngularFilling W G B p s (Set.Ioo 0 b) ∧
      HasCoreData W G B p s (Set.Ioo 0 b) (rotatePoint 0 north) (cross north) Ψ'
        (fun _ => 4) (fun _ => -8) 4 4 0 ∧
      HasPrimitiveSignature G (cross north) Ψ' 1 (-1) ∧
      RankOne.Covers W G B p (rotatePoint 0 north) (cross north) Ψ' 4 4 0 (-1) ⟨2, 1 / 2⟩ d ∧
      d.HasRows := by
  obtain ⟨W, b, hb, hq, hf, hc, hs, -, -, hd, hr, -⟩ := h
  exact ⟨dilate '' W, b, hb, q_pos hq, filling hf, core hf hc hq, signature hs, cover hd, hr⟩

public theorem doubled {Ψ : E3 → ℝ} {n : E3 → E3} {p₀ : ℝ} {d : RankOne.Disk}
    (h : UnitControl Ψ n p₀ d) : DoubledControl Ψ p₀ := by
  obtain ⟨W, b, hb, hq, hf, hc, hs, -⟩ := reflected h
  exact ⟨W, b, hb, hq, hf, hc, hs⟩

end QS.RankOneCircleWitness

public theorem QS.RankOneCircle_witness.proof : QS.RankOneCircle_witness := by
  intro p₀
  obtain ⟨dV, hV⟩ := QS.RankOneDiskWitness.vertical p₀
  obtain ⟨dL, hL⟩ := QS.RankOneDiskWitness.radial p₀
  exact ⟨⟨dV, hV⟩, ⟨dL, hL⟩, QS.RankOneCircleWitness.doubled hV.1,
    QS.RankOneCircleWitness.doubled hL.1⟩
