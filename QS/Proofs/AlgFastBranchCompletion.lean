module

public import QS.Proofs.AlgFastBranchJets
import Mathlib.RingTheory.Filtration

/-! A presentation of the completion by compatible jets.
Artin-Rees prevents the parameter from disappearing on a component.
Each generalized weight stabilizes, including its nilpotence exponent. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (p : Fixed A)

def limit : Subalgebra ℂ (∀ n : ℕ, A ⧸ p.m^n) where
  carrier := {x | ∀ {i j : ℕ} (h : i ≤ j), p.cut h (x j) = x i}
  mul_mem' := by intro x y hx hy i j h; exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx h) (hy h))
  add_mem' := by intro x y hx hy i j h; exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx h) (hy h))
  one_mem' := by intro i j h; exact map_one (p.cut h)
  zero_mem' := by intro i j h; exact map_zero (p.cut h)
  algebraMap_mem' := by intro c i j h; exact (p.cut h).commutes c

abbrev Ring := ↥p.limit

def ev (n : ℕ) : p.Ring →ₐ[ℂ] A ⧸ p.m^n :=
  (Pi.evalAlgHom ℂ _ n).comp p.limit.val

theorem ev_cut {i j} (h : i ≤ j) (x : p.Ring) : p.cut h (p.ev j x) = p.ev i x :=
  x.property h

theorem ext {x y : p.Ring} (he : ∀ n, p.ev n x = p.ev n y) : x = y :=
  Subtype.ext (funext he)

theorem ext_two {x y : p.Ring} (he : ∀ n, 2 ≤ n → p.ev n x = p.ev n y) : x = y := by
  apply p.ext
  intro n
  rw [← p.ev_cut (Nat.le_add_right n 2), he _ (by omega), p.ev_cut]

def embed : A →ₐ[ℂ] p.Ring where
  toFun x := ⟨fun n => p.q n x, fun h => p.cut_q h x⟩
  map_zero' := p.ext fun n => map_zero (p.q n)
  map_one' := p.ext fun n => map_one (p.q n)
  map_mul' x y := p.ext fun n => map_mul (p.q n) x y
  map_add' x y := p.ext fun n => map_add (p.q n) x y
  commutes' c := p.ext fun n => (p.q n).commutes c

theorem ev_embed (n : ℕ) (x : A) : p.ev n (p.embed x) = p.q n x := rfl

def Δ : Derivation ℂ p.Ring p.Ring :=
  Derivation.mk' {
    toFun x := ⟨fun n => p.jet n (p.ev n x), fun h => by
      rw [← p.cut_jet, p.ev_cut]⟩
    map_add' := fun x y => p.ext fun n => by
      change p.jet n (p.ev n (x+y)) = p.jet n (p.ev n x) + p.jet n (p.ev n y)
      rw [map_add, map_add]
    map_smul' := fun c x => p.ext fun n => by
      change p.jet n (p.ev n (c • x)) = c • p.jet n (p.ev n x)
      rw [map_smul, Derivation.map_smul]
  } (by
    intro x y
    apply p.ext
    intro n
    change p.jet n (p.ev n (x*y)) = p.ev n x * p.jet n (p.ev n y) +
      p.ev n y * p.jet n (p.ev n x)
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul])

theorem ev_delta (n : ℕ) (x : p.Ring) : p.ev n (p.Δ x) = p.jet n (p.ev n x) := rfl

def piece (i : ℕ) : A →ₗ[ℂ] p.Ring where
  toFun x := ⟨fun n => p.part n i (p.q n x), fun h => by
    rw [← p.part_cut, p.cut_q]⟩
  map_add' x y := p.ext fun n => by
    change p.part n i (p.q n (x+y)) = p.part n i (p.q n x) + p.part n i (p.q n y)
    rw [map_add, map_add]
  map_smul' c x := p.ext fun n => by
    change p.part n i (p.q n (c • x)) = c • p.part n i (p.q n x)
    rw [map_smul, map_smul]

theorem ev_piece (n i : ℕ) (x : A) :
    p.ev n (p.piece i x) = p.part n i (p.q n x) := rfl

theorem piece_diff (i : ℕ) (x : A) : p.piece i (p.D x) = p.Δ (p.piece i x) := by
  apply p.ext
  intro n
  let _ := p.finite n
  exact proj_diff (p.jet n) i (p.q n x)

theorem piece_same (i : ℕ) {x : A} (h : Weight p.D i x) :
    p.piece i x = p.embed x := by
  apply p.ext
  intro n
  let _ := p.finite n
  exact (h.map (p.q n).toLinearMap (p.jet_q n)).proj_same

theorem piece_ne {i j : ℕ} (he : i ≠ j) {x : A} (h : Weight p.D i x) :
    p.piece j x = 0 := by
  apply p.ext
  intro n
  let _ := p.finite n
  rw [map_zero]
  exact (h.map (p.q n).toLinearMap (p.jet_q n)).proj_ne (Nat.cast_injective.ne he)

theorem ev_weight (n i : ℕ) (x : A) : Weight (p.jet n) i (p.ev n (p.piece i x)) := by
  let _ := p.finite n
  exact proj_weight (p.jet n) i (p.q n x)

variable {p} (h : p.Positive)
include h

/-- Weight i is detected modulo any power strictly above i. -/
theorem Positive.detect {x : p.Ring} {i k : ℕ} (hi : i < k)
    (hw : ∀ n, Weight (p.jet n) i (p.ev n x)) (he : p.ev k x = 0) : x = 0 := by
  apply p.ext_two
  intro n hn
  rw [map_zero]
  rcases le_total n k with hl | hl
  · rw [← p.ev_cut hl, he, map_zero]
  obtain ⟨a,ha⟩ := p.onto n (p.ev n x)
  have ha' : a ∈ p.m^k := p.vanish.mp (by rw [← p.cut_q hl, ha, p.ev_cut, he])
  have hh := h.high n hn k (by omega) ha'
  rw [ha] at hh
  let _ := p.finite n
  by_contra hne
  obtain ⟨j,hj,hji⟩ := hh.detect hne (hw n)
  exact (not_le.mpr hi) ((Nat.cast_injective hji : j = i) ▸ hj)

theorem Positive.weight (i : ℕ) (x : A) : Weight p.Δ i (p.piece i x) := by
  have hh := p.ev_weight (i+1) i x
  obtain ⟨m,hm⟩ := weight_iff.mp hh
  have aux (n m : ℕ) :
      p.ev n ((lower p.Δ i)^[m] (p.piece i x)) =
        (lower (p.jet n) i)^[m] (p.ev n (p.piece i x)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lower_apply, lower_apply,
        map_sub, map_smul, ev_delta, ih]
  refine weight_iff.mpr ⟨m,h.detect (Nat.lt_succ_self i) ?_ (by rw [aux,hm])⟩
  intro n
  rw [aux]
  clear hm
  induction m with
  | zero => exact p.ev_weight _ _ _
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.down

theorem Positive.simple_one (x : A) : p.Δ (p.piece 1 x) = p.piece 1 x := by
  apply sub_eq_zero.mp
  refine h.detect (by decide : 1 < 2) ?_ ?_
  · intro n
    rw [map_sub,ev_delta]
    exact (p.ev_weight n 1 x).diff.sub (p.ev_weight n 1 x)
  · rw [map_sub,ev_delta,ev_piece,Nat.cast_one,h.simple,sub_self]

theorem Positive.constant {x : A} {c : ℂ} (hx : x - algebraMap ℂ A c ∈ p.m) :
    p.piece 0 x = algebraMap ℂ p.Ring c := by
  have hc : Weight p.D ((0:ℕ) : ℂ) (algebraMap ℂ A c) := by
    rw [Nat.cast_zero]
    exact .scalar _ _
  rw [← p.embed.commutes, ← p.piece_same 0 hc, ← sub_eq_zero, ← map_sub]
  refine h.detect (by decide : 0 < 1) (fun n => p.ev_weight n _ _) ?_
  rw [ev_piece,p.vanish.mpr (by rwa [pow_one]),map_zero]

theorem Positive.product (x y : A) (i : ℕ) :
    p.piece i (x*y) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal i, p.piece q.1 x * p.piece q.2 y := by
  apply p.ext_two
  intro n hn
  let _ := p.finite n
  simp only [ev_piece, map_mul, map_sum]
  exact (h.all n hn x).convolve (h.all n hn y) i

omit h in
theorem regular_parameter [IsNoetherianRing A] [IsDomain A] (z : A) (hz : z ≠ 0)
    (a : p.Ring) (he : p.embed z * a = 0) : a = 0 := by
  obtain ⟨k,hk⟩ := Ideal.exists_pow_inf_eq_pow_smul p.m (Ideal.span {z})
  apply p.ext
  intro n
  obtain ⟨x,hx⟩ := p.onto (n+k) (p.ev (n+k) a)
  have hxz : x*z ∈ p.m^(n+k) := p.vanish.mp (by
    rw [map_mul, hx, ← ev_embed, mul_comm, ← map_mul, he, map_zero])
  have hk' := hk (n+k) (by omega)
  simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel] at hk'
  have hs : x*z ∈ (p.m^(n+k) ⊓ Ideal.span {z} : Ideal A) :=
    ⟨hxz,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)⟩
  rw [hk'] at hs
  have hp : x*z ∈ p.m^n * Ideal.span {z} :=
    (mul_le_mul_right (show (p.m^k ⊓ Ideal.span {z} : Ideal A) ≤ Ideal.span {z} from inf_le_right) _) hs
  obtain ⟨y,hy,hyx⟩ := Ideal.mem_mul_span_singleton.mp hp
  rw [mul_right_cancel₀ hz hyx] at hy
  rw [← p.ev_cut (Nat.le_add_right n k), ← hx, p.cut_q, p.vanish.mpr hy, map_zero]

end

end QS.ParticularAlg.Fast.Branch.Fixed
