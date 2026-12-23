module

public import QS.Proofs.ParticularAlgFrame
public import QS.Proofs.AlgFastBranchJets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Moving from the local algebra to all the state germs. A common
power of the parameter clears every expression built using arithmetic
and differentiation. In particular no assumption about the extension
of a specialization to a field of meromorphic germs is needed. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure HahnSeries LaurentSeries TaylorField

noncomputable section

variable {A F : Type} [CommRing A] [Algebra ℂ A] [Field F] [Algebra ℂ F]
  {d : PressureData} {s : ℝ}

structure Model (d : PressureData) (s : ℝ) (A : Type) [CommRing A] [Algebra ℂ A] where
  p : Fixed A
  ι : A →ₐ[ℂ] Germ
  inj : Function.Injective ι
  z : A
  X : A
  V : A
  U : A
  κ : ℂ
  sq : κ^2 = -4
  k : ι z * taylorAt d.k s = algebraMap ℂ Germ κ
  x : ι z * taylorAt d.x s = ι X
  speed : ι z * taylorAt d.pD s = ι (X+V)
  normal : ι z * taylorAt d.Yc s = ι U
  parameter : p.D z = z
  scale : ∀ a, ι z * derivative ℂ (ι a) = -ι V * ι (p.D a)
  center : X ∈ p.m ∧ V-1 ∈ p.m ∧ U ∈ p.m

namespace Model

variable (w : Model d s A) {f g : Germ} {n : ℕ} {a : A}

theorem zne : w.z ≠ 0 := by
  intro e
  have he := w.k
  rw [e,map_zero,zero_mul] at he
  have ha := (algebraMap ℂ Germ).injective (he.symm.trans (map_zero _).symm)
  have hs := w.sq
  rw [ha] at hs
  norm_num at hs

theorem ik : w.ι (w.z * algebraMap ℂ A w.κ⁻¹) = (taylorAt d.k s)⁻¹ := by
  have hn : w.κ ≠ 0 := by intro e; have := w.sq; rw [e] at this; norm_num at this
  apply eq_inv_of_mul_eq_one_left
  rw [map_mul, w.ι.commutes, mul_right_comm, w.k, ← map_mul, mul_inv_cancel₀ hn,map_one]

theorem d_scale (n : ℕ) :
    w.ι w.z * derivative ℂ (w.ι w.z ^ n) = -w.ι w.V * ((n : Germ)*w.ι w.z ^ n) := by
  induction n with
  | zero => rw [pow_zero,derivative_one,Nat.cast_zero,zero_mul,mul_zero,mul_zero]
  | succ n ih =>
    rw [pow_succ,derivative_mul,mul_add,← mul_assoc,ih,mul_left_comm (w.ι w.z) (_^n),
      w.scale,w.parameter,Nat.cast_succ]
    ring

theorem d_clear (h : w.ι a = w.ι w.z ^ n * f) :
    w.ι (w.V * (n*a - w.p.D a)) = w.ι w.z ^ (n+1) * derivative ℂ f := by
  have ht := w.scale a
  rw [h,derivative_mul,mul_add,← mul_assoc,w.d_scale] at ht
  rw [map_mul,map_sub,map_mul,map_natCast,h,pow_succ]
  linear_combination -ht

def Clears (f : Germ) : Prop := ∃ (n : ℕ) (a : A), w.ι a = w.ι w.z^n * f

theorem clears (x : state d s) : w.Clears x := by
  rcases x with ⟨x,hx⟩
  change Built d s x at hx
  change w.Clears x
  induction hx with
  | k => exact ⟨1,algebraMap ℂ A w.κ,by rw [pow_one,w.k,w.ι.commutes]⟩
  | ik => exact ⟨0,_,by rw [pow_zero,one_mul]; exact w.ik⟩
  | x => exact ⟨1,_,by rw [pow_one]; exact w.x.symm⟩
  | p => exact ⟨1,_,by rw [pow_one]; exact w.speed.symm⟩
  | T => exact ⟨1,_,by rw [pow_one]; exact w.normal.symm⟩
  | scalar c => exact ⟨0,algebraMap ℂ A c,by rw [pow_zero,one_mul,w.ι.commutes]⟩
  | add ha hb ha' hb' =>
    obtain ⟨i,a,he⟩ := ha'
    obtain ⟨j,b,hf⟩ := hb'
    refine ⟨i+j,w.z^j*a+w.z^i*b,?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,he,hf,pow_add]
    ring
  | mul ha hb ha' hb' =>
    obtain ⟨i,a,he⟩ := ha'
    obtain ⟨j,b,hf⟩ := hb'
    exact ⟨i+j,a*b,by rw [map_mul,he,hf,pow_add,mul_mul_mul_comm]⟩
  | deriv ha ih =>
    obtain ⟨i,a,he⟩ := ih
    exact ⟨i+1,_,w.d_clear he⟩

omit [Algebra ℂ F] in
theorem mon_unit : mon F 1 * mon F (-1) = 1 := by
  rw [mon,mon,single_mul_single,add_neg_cancel,one_mul,single_zero_one]

omit [Algebra ℂ F] in
theorem mon_ne : mon F 1 ≠ 0 := left_ne_zero_of_mul_eq_one (mon_unit (F := F))

variable (χ : A →ₐ[ℂ] F⸨X⸩)

def value (x : state d s) : F⸨X⸩ :=
  χ (w.clears x).choose_spec.choose / mon F 1 ^ (w.clears x).choose

variable (hz : χ w.z = mon F 1)
include hz

theorem spec (x : state d s) (ha : w.ι a = w.ι w.z^n * x.val) :
    mon F 1 ^ n * w.value χ x = χ a := by
  let i := (w.clears x).choose
  let b := (w.clears x).choose_spec.choose
  have hb : w.ι b = w.ι w.z^i * x.val := (w.clears x).choose_spec.choose_spec
  have he : w.z^n * b = w.z^i * a := by
    apply w.inj
    rw [map_mul,map_mul,map_pow,map_pow,ha,hb,mul_left_comm]
  change _ * (χ b / mon F 1 ^ i) = _
  rw [← mul_div_assoc, div_eq_iff (pow_ne_zero i mon_ne), mul_comm (χ a)]
  simpa only [map_mul,map_pow,hz] using congrArg χ he

def hom (hz : χ w.z = mon F 1) : state d s →ₐ[ℂ] F⸨X⸩ where
  toFun := w.value χ
  map_zero' := by simpa using w.spec χ hz 0 (n := 0) (a := 0) (by simp)
  map_one' := by simpa using w.spec χ hz 1 (n := 0) (a := 1) (by simp)
  map_add' := by
    intro x y
    obtain ⟨i,a,he⟩ := w.clears x
    obtain ⟨j,b,hf⟩ := w.clears y
    apply mul_left_cancel₀ (pow_ne_zero (i+j) (mon_ne (F := F)))
    rw [w.spec χ hz (x+y) (a := w.z^j*a+w.z^i*b) (by
      rw [map_add,map_mul,map_mul,map_pow,map_pow,he,hf,Subalgebra.coe_add,pow_add]
      ring),map_add,map_mul,map_mul,map_pow,map_pow,hz,← w.spec χ hz x he,← w.spec χ hz y hf,
      pow_add]
    ring
  map_mul' := by
    intro x y
    obtain ⟨i,a,he⟩ := w.clears x
    obtain ⟨j,b,hf⟩ := w.clears y
    apply mul_left_cancel₀ (pow_ne_zero (i+j) (mon_ne (F := F)))
    rw [w.spec χ hz (x*y) (a := a*b) (by
      rw [map_mul,he,hf,Subalgebra.coe_mul,pow_add,mul_mul_mul_comm]),map_mul,
      ← w.spec χ hz x he,← w.spec χ hz y hf,pow_add,mul_mul_mul_comm]
  commutes' c := by
    simpa using w.spec χ hz (algebraMap ℂ _ c) (n := 0) (a := algebraMap ℂ A c) (by simp)

theorem eval_one (x : state d s) (ha : w.ι w.z * x.val = w.ι a) :
    w.hom χ hz x = mon F (-1) * χ a := by
  apply mul_left_cancel₀ (mon_ne (F := F))
  rw [← mul_assoc,mon_unit,one_mul]
  change mon F 1 * w.value χ x = χ a
  simpa only [pow_one] using w.spec χ hz x (n := 1) (a := a) (by rw [pow_one,ha])

omit hz in
theorem delta_shift (L : Derivation ℂ F F) (f : F⸨X⸩) (n : ℕ) :
    delta L (mon F 1 ^ n * f) =
      (n : F⸨X⸩)*(mon F 1 ^ n*f) + mon F 1 ^ n * delta L f := by
  have he : mon F 1 ^ n = single (n:ℤ) 1 := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero,single_zero_one]
    | succ n ih => rw [pow_succ,ih,mon,single_mul_single,one_mul,Nat.cast_succ]
  rw [he,← single_zero_natCast]
  ext i
  simp only [coeff_delta,coeff_single_mul,one_mul,coeff_add,sub_zero, Int.cast_sub,
    Int.cast_natCast]
  ring

theorem intertwine (L : Derivation ℂ F F) (h : ∀ x, χ (w.p.D x) = delta L (χ x))
    (x : state d s) :
    mon F 1 * w.hom χ hz (dStep x) = -χ w.V * delta L (w.hom χ hz x) := by
  obtain ⟨n,a,ha⟩ := w.clears x
  apply mul_left_cancel₀ (pow_ne_zero n (mon_ne (F := F)))
  change _ * (_ * w.value χ (dStep x)) = _ * (_ * delta L (w.value χ x))
  rw [← mul_assoc,← pow_succ,w.spec χ hz (dStep x) (w.d_clear ha),map_mul,map_sub,map_mul,
    map_natCast,h,← w.spec χ hz x ha,delta_shift]
  ring

end Model

end

end QS.ParticularAlg.Fast.Branch
