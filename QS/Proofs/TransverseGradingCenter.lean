module

public import QS.Proofs.TransverseGradingCurve
public import QS.Proofs.TransverseAlgProjection
import Mathlib.Tactic.Ring

/-! Read the supplied Center on the affine chart at F. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch HahnSeries LaurentSeries

noncomputable section

private theorem initial_values {R : Type} [CommRing R] (α : R →+* ℂ) {X T V L : R}
    (hx : α X = 0) (ht : α T = 0) (hv : α V = -4) (hl : α L = 1) :
    α (V+4) = 0 ∧ α (L-1) = 0 ∧ α (denom X (-T) (V+4)) = -4 := by
  simp [denom,hx,ht,hv,hl]
  rw [map_ofNat,neg_add_cancel]

variable [CharZero LField] {z : Jet LField} {J : LField}

theorem chart (h : Path z) (hj : J^2 = -1) (hf : Center z J) :
    ∃ (B : Subalgebra ℂ LField) (w : Site z B), Nonempty (Curve w h) := by
  obtain ⟨pn,A,φ,n,r,hJ,hc,ht,pos,speed,j,kill,reg,diff,low,move,
    ⟨hx,ex⟩,⟨ha,ea⟩,⟨hb,eb⟩,⟨hs,es⟩,⟨hy,ey⟩⟩ := hf
  let X : A := ⟨_,hx⟩
  let T : A := ⟨_,ht⟩
  let Y : A := ⟨_,hy⟩ + 4
  let L : A := ⟨_,ha⟩ - 1
  let d := denom X (-T) Y
  have hL : L.val = a z := by
    change z.D z.G/(2*z.G*z.p)-1 = (z.D z.G/(2*z.G)-z.p)/z.p
    rw [sub_div,div_self pn,div_div]
  let α : A →+* ℂ := initial (B := A) φ.toRingHom reg
  have td : α T = 0 := low _ pos
  obtain ⟨yd,ld,fe⟩ := initial_values (R := A) α (X := X) (T := T)
    (V := ⟨_,hy⟩) (L := ⟨_,ha⟩) ex td ey ea
  obtain ⟨v,hv,ve⟩ := root_unit (reg d) fe
  obtain ⟨u₀,he⟩ := scale_root h pn
  obtain ⟨u,hu,un⟩ := Pair.choose (φ := φ) d (u := u₀) he ve
  let B := Algebra.adjoin ℂ (basisSet z u)
  have gen : basisSet z u ⊆ B := Algebra.subset_adjoin
  have const := Pair.constant (u := u) (v := v) hj hJ j
  have px : Pair φ u v (x z) (φ X) := .base X
  have pt : Pair φ u v (t z) (φ T) := .base T
  have pa : Pair φ u v (a z) (φ L) := hL ▸ Pair.base L
  have pb : Pair φ u v (b z) (φ ⟨_,hb⟩) := .base (⟨_,hb⟩ : A)
  have ps : Pair φ u v (s z) (φ ⟨_,hs⟩) := .base (⟨_,hs⟩ : A)
  have py : Pair φ u v (y z) (φ Y) := .base Y
  have pc : Pair φ u v (c z) 0 := by
    rw [← kill]; exact .base (⟨_,hc⟩ : A)
  have covered (l : B) : ∃ w, Pair φ u v l.val w := by
    obtain ⟨l,hl⟩ := l
    change ∃ w, Pair φ u v l w
    induction hl using Algebra.adjoin_induction with
    | mem q hq =>
      simp only [basisSet,Set.mem_insert_iff,Set.mem_singleton_iff] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨_,px⟩
      · exact ⟨_,pt.neg⟩
      · exact ⟨_,pa⟩
      · exact ⟨_,pb⟩
      · exact ⟨_,ps⟩
      · exact ⟨_,py⟩
      · exact ⟨_,pc⟩
      · exact ⟨_,.root⟩
    | algebraMap a => exact ⟨_,const a⟩
    | add _ _ _ _ l r => exact ⟨_,l.choose_spec.add r.choose_spec⟩
    | mul _ _ _ _ l r => exact ⟨_,l.choose_spec.mul r.choose_spec⟩
  obtain ⟨ρ,hρ⟩ := Pair.extend un const covered
  have hr (a : B) : Reg (ρ a) := (hρ a).regular reg hv
  let χ : B →ₐ[ℂ] ℂ := origin ρ hr
  have zero {l m} (hl : l ∈ B) (p : Pair φ u v l m) (e : m.coeff 0 = 0) :
      Van (B := B) (RingHom.ker χ.toRingHom) 1 l := by
    apply Van.here (a := (⟨l,hl⟩ : B))
    change (ρ ⟨l,hl⟩).coeff 0 = 0
    rw [un _ _ _ (hρ _) p,e]
  have mt : t z ∈ B := neg_mem_iff.mp (gen (by simp [basisSet]))
  let w : Site z B := {
    χ := χ
    u := ⟨u,gen (by simp [basisSet])⟩
    gen := rfl
    pn := pn
    scalar := fun a => by rw [QS.PressurePlace.mapR]; exact B.algebraMap_mem _
    const := realDeriv h
    root := hu
    vx := zero (gen (by simp [basisSet])) px ex
    vt := zero mt pt td
    va := zero (gen (by simp [basisSet])) pa ld
    vb := zero (gen (by simp [basisSet])) pb eb
    vs := zero (gen (by simp [basisSet])) ps es
    vy := zero (gen (by simp [basisSet])) py yd
    vc := zero (gen (by simp [basisSet])) pc coeff_zero }
  have eq : ρ w.T = -φ T := un _ _ _ (hρ _) pt.neg
  refine ⟨B,w,⟨ρ,n,r,pos,speed,hr,fun _ => rfl,?_,un _ _ _ (hρ w.C) pc,?_,?_⟩⟩
  · have step (a : A) : ∃ l : Δ z a ∈ A, φ ⟨_,l⟩ = euler n r (φ a) := by
      obtain ⟨l,e⟩ := diff a
      exact ⟨l,(euler_law pos).mpr e⟩
    intro a
    exact un _ _ _ (hρ _) ((hρ a).deriv (deriv h.toCorrect) (euler_deriv n r) step d hu ve)
  · intro i hi
    rw [eq,coeff_neg,show (φ T).coeff i = 0 from low i hi,neg_zero]
  · rw [eq,coeff_neg]
    exact neg_ne_zero.mpr move

end
end QS.RankTransverse.V.Fast.Grading
