module

public import QS.Proofs.AlgFastBranchAngular
import Mathlib.Tactic.Ring

/-! A section in the completed ring. Coefficient i factors through
the (i+1)-st jet. At the distinguished exponent this functional
picks out exactly one generalized weight. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch PowerSeries

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Fixed A}

structure Section (p : Fixed A) where
  φ : A →ₐ[ℂ] PowerSeries ℂ
  n : ℕ
  r : ℕ
  pos : 0 < n
  speed : r = 1 ∨ r = 3
  center : ∀ x ∈ p.m, constantCoeff (φ x) = 0
  deriv : ∀ x i, (n:ℂ)*coeff i (φ (p.D x)) = (r:ℂ)*i*coeff i (φ x)

namespace Section

variable (f : Section p)

theorem low {i k : ℕ} (hi : i < k) {x : A} (hx : x ∈ p.m^k) : coeff i (f.φ x) = 0 := by
  have he : p.m.map f.φ ≤ Ideal.span {X} :=
    Ideal.map_le_iff_le_comap.mpr fun x h =>
      Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr (f.center x h))
  have hm := Ideal.mem_map_of_mem (f.φ : A →ₐ[ℂ] PowerSeries ℂ) hx
  rw [Ideal.map_pow] at hm
  have h := Ideal.pow_right_mono he k hm
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff] at h
  exact h i hi

def read (i : ℕ) : (A ⧸ p.m^(i+1)) →ₗ[ℂ] ℂ :=
  ((p.m^(i+1) : Ideal A).restrictScalars ℂ).liftQ
    ((coeff i).comp f.φ.toLinearMap) (fun _ hx => f.low (Nat.lt_succ_self i) hx)

def slot (i : ℕ) : p.Ring →ₗ[ℂ] ℂ := (f.read i).comp (p.ev (i+1)).toLinearMap

theorem slot_eq {i k : ℕ} (hi : i < k) {x : p.Ring} {a : A} (ha : p.ev k x = p.q k a) :
    f.slot i x = coeff i (f.φ a) := by
  change f.read i (p.ev (i+1) x) = _
  rw [← p.ev_cut (show i+1 ≤ k from hi),ha,p.cut_q]
  rfl

theorem embed (i : ℕ) (x : A) : f.slot i (p.embed x) = coeff i (f.φ x) := rfl

def series (x : p.Ring) : PowerSeries ℂ := PowerSeries.mk (fun i => f.slot i x)

theorem coeff_series (x : p.Ring) (i : ℕ) : coeff i (f.series x) = f.slot i x :=
  coeff_mk _ _

theorem product (x y : p.Ring) : f.series (x*y) = f.series x*f.series y := by
  ext i
  obtain ⟨a,ha⟩ := p.onto (i+1) (p.ev (i+1) x)
  obtain ⟨b,hb⟩ := p.onto (i+1) (p.ev (i+1) y)
  have he : p.ev (i+1) (x*y) = p.q (i+1) (a*b) := by rw [map_mul,map_mul,ha,hb]
  rw [coeff_series,f.slot_eq (Nat.lt_succ_self i) he,map_mul,coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ hj
  have h : j+k = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [coeff_series,coeff_series,f.slot_eq (show j < i+1 by omega) ha.symm,
    f.slot_eq (show k < i+1 by omega) hb.symm]

def hom : p.Ring →ₐ[ℂ] PowerSeries ℂ where
  toFun := f.series
  map_add' a b := by ext i; rw [coeff_series,map_add,map_add,coeff_series,coeff_series]
  map_mul' := f.product
  map_zero' := by ext i; rw [coeff_series,map_zero,map_zero]
  map_one' := by
    ext i
    rw [coeff_series,← map_one p.embed,f.embed,map_one]
  commutes' c := by
    ext i
    rw [coeff_series,← p.embed.commutes,f.embed,f.φ.commutes]

theorem coeff_hom (x : p.Ring) (i : ℕ) : coeff i (f.hom x) = f.slot i x :=
  f.coeff_series x i

theorem hom_embed (x : A) : f.hom (p.embed x) = f.φ x := by
  ext i
  rw [coeff_hom,embed]

theorem along (x : p.Ring) : f.slot f.n (p.Δ x) = f.r*f.slot f.n x := by
  obtain ⟨a,ha⟩ := p.onto (f.n+1) (p.ev (f.n+1) x)
  have hd : p.ev (f.n+1) (p.Δ x) = p.q (f.n+1) (p.D a) := by
    rw [Fixed.ev_delta,← ha,Fixed.jet_q]
  rw [f.slot_eq (Nat.lt_succ_self _) hd,f.slot_eq (Nat.lt_succ_self _) ha.symm]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr f.pos.ne' : (f.n:ℂ) ≠ 0)
  rw [f.deriv,mul_comm (f.r:ℂ),mul_assoc]

theorem select (x : A) (i : ℕ) :
    f.read i (p.part (i+1) ((f.r:ℂ)*i/f.n) (p.q (i+1) x)) = coeff i (f.φ x) := by
  let k := i+1
  let _ := p.finite k
  let μ : ℂ := f.r*i/(f.n:ℂ)
  have he (v : A ⧸ p.m^k) : f.read i (p.jet k v) = μ*f.read i v := by
    obtain ⟨y,rfl⟩ := p.onto k v
    change coeff i (f.φ (p.D y)) = μ * coeff i (f.φ y)
    unfold μ
    rw [div_mul_eq_mul_div,eq_div_iff (Nat.cast_ne_zero.mpr f.pos.ne'),
      mul_comm,f.deriv]
  change f.read i (proj (p.jet k) μ (p.q k x)) = f.read i (p.q k x)
  generalize p.q k x = v
  induction v using weight_induction (p.jet k) with
  | add v w h g => rw [map_add,map_add,map_add,h,g]
  | pure b v h =>
    by_cases e : b = μ
    · subst b; rw [h.proj_same]
    rw [h.proj_ne e,map_zero]
    obtain ⟨j,hj⟩ := weight_iff.mp h
    clear h
    induction j generalizing v with
    | zero => rw [show v = 0 from hj,map_zero]
    | succ j ih =>
      rw [Function.iterate_succ_apply] at hj
      have hv := ih _ hj
      rw [lower_apply,map_sub,he,map_smul,smul_eq_mul,← sub_mul] at hv
      exact ((mul_eq_zero.mp hv.symm).resolve_left (sub_ne_zero.mpr (Ne.symm e))).symm

theorem selected (x : A) : f.slot f.n (p.piece f.r x) = coeff f.n (f.φ x) := by
  have he := f.select x f.n
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr f.pos.ne')] at he
  exact he

theorem of_pieces {x : A} (h : ∀ i, f.hom (p.piece i x) = 0) (hp : p.Positive) :
    f.φ x = 0 := by
  ext i
  rw [← f.select x i,map_zero]
  let μ : ℂ := f.r*i/(f.n:ℂ)
  by_cases e : ∃ j : ℕ, (j:ℂ) = μ
  · obtain ⟨j,hj⟩ := e
    change f.read i (p.part (i+1) μ (p.q (i+1) x)) = 0
    rw [← hj]
    change f.slot i (p.piece j x) = 0
    rw [← coeff_hom,h,map_zero]
  have hi : i+1 ≤ i+2 := by omega
  let _ := p.finite (i+2)
  have hz : p.part (i+2) μ (p.q (i+2) x) = 0 :=
    (hp.all _ (by omega : 2 ≤ i+2) x).vanish (fun j _ hj => e ⟨j,hj⟩)
  change f.read i (p.part (i+1) μ (p.q (i+1) x)) = 0
  rw [← p.cut_q hi,p.part_cut,hz,map_zero,map_zero]

end Section
end
end QS.RankTransverse.V.Fast.Grading
