module

public import QS.Proofs.AlgFastBranchThick
public import QS.Proofs.AlgFastBranchNormalRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Eliminating the extra curve by its normal equations. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure QS.ParticularAlg.Fast.Branch.Signed.Normal

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {P : Ideal u.horizon} {f : u.Regular}

-- Compare the induced derivation with the five normalized equations.
set_option maxHeartbeats 800000 in
theorem ExtraCurve.normal (e : u.ExtraCurve P) (f : u.Regular)
    {A : Type} [CommRing A] [Algebra ℂ A] (q : u.horizon →ₐ[ℂ] A) (D : Derivation ℂ A A)
    (diff : ∀ z, D (q z) = q (f.δ z)) (hc : q u.c₀ = 0) (hl : q u.ℓ = 0)
    (pair : ∀ {a b : u.horizon}, a ∈ P → b ∈ P → q a * q b = 0) :
    let t := q u.t₀
    let x := q u.x₀
    let y := q u.y₀
    let a := ea t (q u.a₀)
    let b := eb t (q u.b₀)
    let v := es t (q u.s₀)
    ∃ V : Derivation ℂ A A, Normal.Flow V t x y a b v ∧
      Normal.value t x y a b v Normal.pressure = 0 := by
  have n : Null (q u.x₀) (q u.y₀) (ea (q u.t₀) (q u.a₀)) (eb (q u.t₀) (q u.b₀))
      (es (q u.t₀) (q u.s₀)) := by
    have ha : ea (q u.t₀) (q u.a₀) = q ((u.t₀+1)*u.a₀-2*(u.t₀-1)) := by
      simp only [ea,map_add,map_mul,sub_image,map_one,map_ofNat]
    have hb : eb (q u.t₀) (q u.b₀) = q ((u.t₀+1)*u.b₀-4) := by
      simp only [eb,map_add,map_mul,sub_image,map_one,map_ofNat]
    have hs : es (q u.t₀) (q u.s₀) = q ((u.t₀+1)^2*u.s₀+8*(3*u.t₀-1)) := by
      simp only [es,map_add,map_mul,sub_image,map_one,map_ofNat,map_pow]
    rw [ha,hb,hs]
    exact ⟨pair e.x e.x,pair e.x e.y,pair e.x e.a,pair e.x e.b,pair e.x e.s,
      pair e.y e.y,pair e.y e.a,pair e.y e.b,pair e.y e.s,pair e.a e.a,pair e.a e.b,
      pair e.a e.s,pair e.b e.b,pair e.b e.s,pair e.s e.s⟩
  obtain ⟨d',d'',h₀⟩ := section_rows f q hc hl
  have m := map_remainder f q
  have st (z : u.horizon) (hz : q z = 0) : q (f.δ z) = 0 :=
    by rw [← diff,hz,map_zero]
  have rate := scaled_pressure f q hc hl n.xy st f.remainder 1 1 rfl
  rw [Nat.cast_one,one_mul,sub_eq_zero] at rate
  simp only [← diff] at m h₀
  refine normal_rows D n h₀ m ?_ ?_ ?_ ?_ ?_
  · simp only [diff,f.dx,xRate,rate₀,map_add,map_mul,sub_image,map_pow,hc]
    ring
  · simp only [diff,f.dt,map_mul,sub_image,map_pow,map_one]
  · simp only [diff,f.db,rate₀,map_mul,sub_image]
  · simp only [diff,f.dy,map_mul,sub_image,map_ofNat,map_one]
  simp only [diff,rate,rate₀,map_mul,sub_image,map_ofNat]

-- Instantiate the five equations in the quotient, then descend to an arbitrary fibre.
set_option maxHeartbeats 900000 in
/-- The normal rank test at t=0 on the extra curve. -/
theorem ExtraCurve.exclude (e : u.ExtraCurve P) (g : Section f.δ P)
    (ht : ∀ z, u.t₀-algebraMap ℂ _ z ∉ P) : False := by
  obtain ⟨χ,ht',hp⟩ := e.specialize g ht
  have ht₀ : u.t₀ ∉ P := by
    intro hh
    apply ht 0
    rw [map_zero,show u.t₀-0 = u.t₀ by ring]
    exact hh
  apply Normal.close e g ht' hp ht₀
  intro R _ _ π hi hπ
  obtain ⟨B,hB,hA,q,δ,φ,diff,van,he⟩ := differential_quotient (A := u.horizon)
    f.δ (thick u P) (Normal.stable g) π hi
  have hpair {a b : u.horizon} (ha : a ∈ P) (hb : b ∈ P) : q a * q b = 0 := by
    rw [← map_mul]
    exact van _ (Normal.pair ha hb)
  obtain ⟨D,f',h'⟩ := e.normal f q δ diff (van _ kill_c) (van _ kill_l) hpair
  have hr := Normal.rank (f'.rows φ (by rw [he,hπ]) h')
  simpa only [ea,eb,es,map_mul,map_add,map_sub,sub_image,map_pow,map_ofNat,map_one,he] using hr

end

end QS.ParticularAlg.Fast.Branch.Signed
