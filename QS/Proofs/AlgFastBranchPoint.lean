module

public import QS.Proofs.AlgFastBranchCoordinates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The maximal ideal and differential at F, including the two
additional affine coordinates. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Coordinates

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {w : Coordinates A}
  {δ : Derivation ℂ A A}

private theorem scalar_cancel {R : Type} [CommRing R] [Algebra ℂ R] (n : ℕ) (hn : n ≠ 0)
    {x : R} (h : (n:R)*x = 0) : x = 0 := by
  have he : (n:ℂ) • x = 0 := by rw [Algebra.smul_def,map_natCast,h]
  exact (smul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn)

structure Values {B : Type} [CommRing B] [Algebra ℂ B] (w : Coordinates A)
    (φ : A →ₐ[ℂ] B) : Prop where
  x : φ w.x = 0
  t : φ w.t = 0
  a : φ w.a = 1
  b : φ w.b = 0
  s : φ w.s = 0
  y : φ w.Y = -4
  c : φ w.c = 0
  i : φ w.i = 1
  rate : φ w.rate = 1
  sq : φ w.r ^ 2 * (-4) = 1

theorem values {B : Type} [CommRing B] [Algebra ℂ B] {φ : A →ₐ[ℂ] B}
    (h : w.J ≤ RingHom.ker φ) : Values w φ := by
  have hh (u : A) (hu : u ∈ ({w.x,w.t,w.a-1,w.b,w.s,w.Y+4,w.c} : Set A)) :
      φ u = 0 := h (Ideal.subset_span hu)
  have hx := hh w.x (by simp)
  have ht := hh w.t (by simp)
  have ha := hh (w.a-1) (by simp)
  have hb := hh w.b (by simp)
  have hy := hh (w.Y+4) (by simp)
  rw [map_sub,map_one,sub_eq_zero] at ha
  rw [map_add,map_ofNat,add_eq_zero_iff_eq_neg] at hy
  refine ⟨hx,ht,ha,hb,hh _ (by simp),hy,hh _ (by simp),?_,?_,?_⟩
  · have he := congrArg φ w.inv
    rwa [map_mul,map_sub,map_one,hx,sub_zero,mul_one] at he
  · rw [rate,map_sub,map_mul,ha,hb,zero_mul,sub_zero]
  · have he := congrArg φ w.norm
    simpa only [map_mul,map_sub,map_pow,map_one,ht,hy,zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,mul_one] using he

namespace Center

variable (u : w.Center δ)

theorem val : w.Values u.χ := values u.atF

theorem delta_zero (h : w.Flow δ) (z : A) : u.χ (δ z) = 0 := by
  have hz (x : A) (hx : x ∈ w.J^2) : u.χ x = 0 :=
    u.atF (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0) hx)
  have hx := hz _ h.dx
  have hs := hz _ h.ds
  have ha := hz _ h.da
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,map_neg,u.val.x,u.val.t,u.val.a,u.val.b,
    u.val.s,u.val.y,add_zero,mul_zero,zero_add,sub_self,neg_add_cancel] at hx hs ha
  revert z
  apply w.on_generators (P := fun z => u.χ (δ z) = 0)
  · intro x y ha hb; rw [map_add,map_add,ha,hb,add_zero]
  · intro x y ha hb
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,ha,hb,mul_zero,mul_zero,add_zero]
  · intro c; rw [δ.map_algebraMap,map_zero]
  · exact hx
  · rw [h.dt,map_mul,u.val.b,zero_mul]
  · exact scalar_cancel 4 (by decide) ha
  · rw [h.db,map_sub,map_mul,u.val.s,u.val.b,mul_zero,sub_zero]
  · exact hs
  · rw [h.dY,map_mul,map_mul,map_sub,map_sub,map_one,u.val.x,u.val.a]; ring
  · rw [h.dc,map_mul,u.val.c,mul_zero]
  · rw [h.dr,map_mul,map_sub,map_sub,map_one,u.val.x,u.val.rate]; ring
  · have hi := congrArg δ w.inv
    rw [δ.leibniz,map_sub,δ.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at hi
    have hh := congrArg u.χ hi
    simpa only [map_add,map_sub,map_mul,map_one,map_zero,u.val.x,hx,sub_self,mul_zero,sub_zero,
      one_mul,zero_add] using hh

theorem residue (z : A) : ∃ c : ℂ, z - algebraMap ℂ A c ∈ RingHom.ker u.χ :=
  ⟨u.χ z,by rw [RingHom.mem_ker,map_sub,u.χ.commutes]; exact sub_self _⟩

def fixed (h : w.Flow δ) (ht : Two A) : Fixed A where
  m := RingHom.ker u.χ
  D := -w.i • δ
  stable := by
    intro z _
    change u.χ (-w.i * δ z) = 0
    rw [map_mul,u.delta_zero h,mul_zero]
  residue := u.residue
  finite := by
    let _ := w.finite
    let _ : Nontrivial A := ⟨0,1,fun e => zero_ne_one (α := ℂ) (by simpa using congrArg u.χ e)⟩
    obtain ⟨C,hC⟩ := ht.bound _ u.residue
    exact fun n => (hC n).1

theorem generate : RingHom.ker u.χ ≤ w.J ⊔ (RingHom.ker u.χ)^2 := by
  let I := w.J ⊔ (RingHom.ker u.χ)^2
  let q := Ideal.Quotient.mkₐ ℂ I
  have hq : Values w q := values (fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr ((show w.J ≤ I from le_sup_left) hx))
  let φ : A →ₐ[ℂ] (A ⧸ I) := (Algebra.ofId ℂ _).comp u.χ
  have hf : Values w φ := values (by
    intro x hx
    change algebraMap ℂ (A ⧸ I) (u.χ x) = 0
    rw [show u.χ x = 0 from u.atF hx,map_zero])
  have hre : q w.r = φ w.r := by
    have hp : (q w.r - φ w.r)^2 = 0 := by
      change (q w.r - algebraMap ℂ _ (u.χ w.r))^2 = 0
      rw [← q.commutes,← map_sub,← map_pow]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have he : w.r - algebraMap ℂ A (u.χ w.r) ∈ RingHom.ker u.χ := by
        rw [RingHom.mem_ker,map_sub,u.χ.commutes]; exact sub_self _
      exact (show (RingHom.ker u.χ)^2 ≤ I from le_sup_right) (Ideal.pow_mem_pow he _)
    apply sub_eq_zero.mp
    apply scalar_cancel 2 (by decide)
    push_cast
    linear_combination (φ w.r)*hq.sq - (φ w.r + 2*(q w.r-φ w.r))*hf.sq + 4*(φ w.r)*hp
  have heq (z : A) : q z = φ z := by
    revert z
    refine w.on_generators (P := fun z => q z = φ z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hre ?_
    · intro x y ha hb; rw [map_add,map_add,ha,hb]
    · intro x y ha hb; rw [map_mul,map_mul,ha,hb]
    · intro c; rw [q.commutes,φ.commutes]
    all_goals simp only [hq.x,hq.t,hq.a,hq.b,hq.s,hq.y,hq.c,hq.i,
      hf.x,hf.t,hf.a,hf.b,hf.s,hf.y,hf.c,hf.i]
  intro z hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q z = 0
  rw [heq]
  change algebraMap ℂ _ (u.χ z) = 0
  rw [show u.χ z = 0 from hz,map_zero]

end Center

end

end QS.ParticularAlg.Fast.Branch.Coordinates
