module

public import QS.Proofs.MixedArcField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Recovering the two angular components when m is algebraic over ℂ(w,G).
The linear constraint from the derivative of m and the circle relation suffice.
Even in the isotropic case 1+a² = 0 the line has finite intersection since G ≠ 0. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

def coeff (I w : K) := IntermediateField.adjoin ℝ ({I,w} : Set K)

def base (I w G : K) := IntermediateField.adjoin ℝ ({I,w,G} : Set K)

def closure (k : IntermediateField ℝ K) := (algebraicClosure k K).restrictScalars ℝ

theorem in_closure {k : IntermediateField ℝ K} {a : K} :
    a ∈ closure k ↔ IsAlgebraic k a :=
  (IntermediateField.mem_restrictScalars ℝ).trans mem_algebraicClosure_iff

theorem le_closure (k : IntermediateField ℝ K) : k ≤ closure k :=
  fun a h => in_closure.mpr (isAlgebraic_algebraMap (⟨a,h⟩ : k))

theorem closure_sq {k : IntermediateField ℝ K} {a : K} (h : a^2 ∈ closure k) : a ∈ closure k :=
  (IntermediateField.mem_restrictScalars ℝ).mpr (mem_algebraicClosure_of_sq
    (one_mem _) ((IntermediateField.mem_restrictScalars ℝ).mp h) one_ne_zero (one_mul _))

theorem affine_circle {k : IntermediateField ℝ K} {x y a b : K}
    (ha : a ∈ closure k) (hb : b ∈ closure k) (hg : x^2 + y^2 ∈ closure k)
    (hne : x^2 + y^2 ≠ 0) (hy : y = a*x+b) :
    x ∈ closure k ∧ y ∈ closure k := by
  suffices hx : x ∈ closure k from ⟨hx, by rw [hy]; exact add_mem (mul_mem ha hx) hb⟩
  have ht := add_mem (one_mem (closure k)) (pow_mem ha 2)
  have hab := mul_mem ha hb
  have hgb := sub_mem hg (pow_mem hb 2)
  by_cases h : 1+a^2 = 0
  · have ha0 : a ≠ 0 := by intro he; rw [he] at h; norm_num at h
    have hb0 : b ≠ 0 := by
      intro he
      apply hne
      rw [hy, he]
      linear_combination x^2 * h
    have heq : x = (x^2+y^2-b^2)/(2*(a*b)) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero ha0 hb0)), hy]
      linear_combination -(x^2)*h
    exact heq.symm ▸ (div_mem hgb (mul_mem (ofNat_mem _ 2) hab))
  have hs : ((1+a^2)*x+a*b)^2 ∈ closure k := by
    rw [show ((1+a^2)*x+a*b)^2 = (1+a^2)*(x^2+y^2-b^2)+(a*b)^2 by rw [hy]; ring]
    exact add_mem (mul_mem ht hgb) (pow_mem hab 2)
  have hmem := div_mem (sub_mem (closure_sq hs) hab) ht
  rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ h] at hmem

/-- Affine expressions in x with coefficients in L. -/
def InLine (L : IntermediateField ℝ K) (x t : K) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, t = a*x + b

namespace InLine

variable {L : IntermediateField ℝ K} {x a b : K}

theorem const (x : K) (h : a ∈ L) : InLine L x a :=
  ⟨0, zero_mem _, a, h, by ring⟩

theorem coord (L : IntermediateField ℝ K) (x : K) : InLine L x x :=
  ⟨1, one_mem _, 0, zero_mem _, by ring⟩

theorem add (ha : InLine L x a) (hb : InLine L x b) : InLine L x (a+b) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := ha
  obtain ⟨s,hs,t,ht,rfl⟩ := hb
  exact ⟨_, add_mem hu hs, _, add_mem hv ht, by ring⟩

theorem mul (ha : InLine L x a) (hb : b ∈ L) : InLine L x (a*b) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := ha
  exact ⟨_, mul_mem hu hb, _, mul_mem hv hb, by ring⟩

theorem smul (ha : a ∈ L) (hb : InLine L x b) : InLine L x (a*b) := by
  rw [mul_comm]
  exact hb.mul ha

theorem neg (ha : InLine L x a) : InLine L x (-a) := by
  simpa only [mul_neg_one] using ha.mul (neg_mem (one_mem L))

theorem sub (ha : InLine L x a) (hb : InLine L x b) : InLine L x (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem adjoin {D : K → K} (hD : IsRealDeriv D) {S : Set K}
    (hle : IntermediateField.adjoin ℝ S ≤ L)
    (hs : ∀ a ∈ S, InLine L x (D a)) :
    ∀ a ∈ IntermediateField.adjoin ℝ S, InLine L x (D a) := by
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap z => rw [hD.const]; exact const _ (zero_mem _)
  | add z t _ _ ihz iht => rw [hD.add]; exact ihz.add iht
  | mul z t hz ht ihz iht => rw [hD.mul]; exact (ihz.mul (hle ht)).add (smul (hle hz) iht)
  | inv z hz ihz =>
    by_cases hn : z = 0
    · rw [hn, inv_zero, hD.zero]; exact const _ (zero_mem _)
    rw [hD.inv hn]
    exact ihz.neg.mul (pow_mem (inv_mem (hle hz)) _)

end InLine

variable {D : K → K} {I w iw m f x y : K} {c : Profile}

theorem norm_deriv (hD : IsRealDeriv D) (h : IsMovingArc D c w iw m f x y) :
    D (x^2+y^2) = -(w*(x + algebraMap ℝ K c.e*m))/2 := by
  have hq := h.q
  rw [fQ, fE, fG, hD.add, hD.mul, hD.const, h.dw] at hq
  simp only [map_mul, map_ofNat, map_inv₀] at hq
  linear_combination hq/4

theorem affine_of_m (hC : IsComplexConstants D I) (h : IsMovingArc D c w iw m f x y)
    (hne : x^2+y^2 ≠ 0)
    (hm : IsAlgebraic (base I w (x^2+y^2)) m) :
    IsAlgebraic (base I w (x^2+y^2)) x ∧ IsAlgebraic (base I w (x^2+y^2)) y := by
  let k := base I w (x^2+y^2)
  let L := closure k
  have hw : w ∈ L := le_closure k (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hg : x^2+y^2 ∈ L := le_closure k (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hmL : m ∈ L := in_closure.mpr hm
  have hd : ∀ z ∈ k, InLine L x (D z) := by
    apply InLine.adjoin hC.deriv (le_closure k)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h₁|h₁|h₁ <;> rw [h₁]
    · rw [hC.deriv_I]; exact InLine.const _ (zero_mem _)
    · rw [h.dw]; exact InLine.smul (mul_mem (ofNat_mem _ 2) hw) (InLine.coord _ _)
    · rw [norm_deriv hC.deriv h, div_eq_mul_inv]
      exact (InLine.smul hw ((InLine.coord L x).add (InLine.const _
        (mul_mem (L.algebraMap_mem _) hmL)))).neg.mul (inv_mem (ofNat_mem _ 2))
  have hdm := deriv_alg hC.deriv (le_closure k) (P := InLine L x)
    (InLine.const _ (zero_mem _)) (fun h1 h2 => h1.add h2) (fun h1 h2 => h1.mul h2) hd hmL hm
  have hline : InLine L x y := by
    have e : y = (D m - 1) * (w/2) := by
      rw [h.dm]
      linear_combination -y*h.inv
    rw [e]
    exact (hdm.sub (InLine.const _ (one_mem _))).mul (div_mem hw (ofNat_mem _ 2))
  obtain ⟨a,ha,b,hb,hy⟩ := hline
  obtain ⟨hx,hy'⟩ := affine_circle ha hb hg hne hy
  exact ⟨in_closure.mp hx, in_closure.mp hy'⟩

end
end QS.RankMixed.MixedArc
