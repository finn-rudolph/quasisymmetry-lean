module

public import QS.Lib.ActiveClockFieldTorsionLeading
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Translate to the signed direction, then truncate at order two.
For a preliminary lower bound t ∈ (0,2] on E,F this gives an error
of order strictly above t. -/

@[expose] public section

namespace QS.ActiveClock.Torsion

open Packed RowLift Cert MomentField

noncomputable section

def throughTwo (d _ : ℕ) := Nat.ble d 2
def affinePart (d n : ℕ) := Nat.ble (d + 2*n) 2
def allSlots := fixedSlots ++ [44,45,46,47,48,49]

def unitJ : Rule := ⟨1,[47,47],const (-1)⟩
def pn := plus (v 40) (prod [v 47,v 2,sq (v 1)])
def centerU : Rule := ⟨1,[45],plus (plus (v 47) (neg (times (v 40) (v 44)))) (v 48)⟩
def centerV : Rule := ⟨1,[46],plus (plus (v 47)
  (neg (prod [const 2,pn,v 44]))) (v 49)⟩

def translateU (p : Packed) := (keep p throughTwo).rewriteAll
  [centerU,centerU,centerU,centerU,centerU,centerU]
def translateV (p : Packed) := (keep p throughTwo).rewriteAll
  [centerV,centerV,centerV,centerV]
def short (p : Packed) := (keep p affinePart).rewriteAll
  [unitJ,unitJ,unitJ,unitJ,unitJ,unitJ,Frame.rk,Frame.rk,Frame.rn,Frame.rn]

def supported (p : Packed) (S : List ℕ) := accepts p S (fun _ _ => true)

def agree (p q : Packed) :=
  supported p allSlots && supported (translateU p) allSlots &&
  supported (translateV (translateU p)) shiftedUV &&
  check (short (translateV (translateU p))) q

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}
  {S : List ℕ} {p q : Packed} {t : ℚ} {test : ℕ → ℕ → Bool}

theorem truncate (ho : IsOrder o) (hc : ∀ a : ℤ, OrdGe o (a : K) 0)
    (hx : ∀ i ∈ S, OrdGe o (x i) (scale t i))
    (hp : supported p S = true) {r : ℚ}
    (hl : ∀ d n : ℕ, test d n = false → r < (d : ℚ) + n*t) :
    Higher o (val x p - val x (keep p test)) r := by
  simp only [supported, accepts, Bool.and_eq_true] at hp
  have h : ∀ a ∈ p.terms, OrdGe o ((a.1 : K) * mono x a.2) (costs t a.2) := by
    intro a ha
    have hm := mono_form (m := a.2) ho (fun i hi =>
      Initial.refl (hx i (suppOk_spec hp.1.2 i (Polar.term_support (p := p) ha hi))))
    simpa only [zero_add] using ho.ge_mul (hc a.1) hm.bound
  change Higher o (eval x p.terms -
    eval x (p.terms.filter fun a => test (digit a.2 44) (deg a.2))) _
  clear hp
  generalize p.terms = l at *
  induction l with
  | nil => rw [List.filter_nil, eval_nil, sub_self]; exact .zero _ _
  | cons a l ih =>
    have h₁ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [eval_cons, List.filter_cons]
    cases he : test (digit a.2 44) (deg a.2) with
    | true => rw [ite_eq_left rfl, eval_cons, add_sub_add_left_eq_sub]; exact h₁
    | false =>
      rw [ite_eq_right (by decide), add_sub_assoc]
      exact (Higher.of_ge (h a List.mem_cons_self) (hl _ _ he)).add ho h₁

structure Signed (x : ℕ → K) (δ : Derivation ℤ K K) (o : K → ℚ) : Prop extends Tame x δ o where
  j : x 47 ^ 2 = -1
  dj : δ (x 47) = 0
  e : x 48 = E x (x 47)
  f : x 49 = F x (x 47)
  oj : o (x 47) = 0
  epos : Higher o (x 48) 0
  fpos : Higher o (x 49) 0
  gu : OrdGe o (x 45) 0
  gv : OrdGe o (x 46) 0
  estE : LogOrder.Estimate o δ (x 44) (x 46) (x 48)
  estF : LogOrder.Estimate o δ (x 44) (x 46) (x 49)

namespace Signed

variable (s : Signed x δ o)
include s

theorem j_ne : x 47 ≠ 0 := by
  intro h
  have h' := s.j
  rw [h] at h'
  norm_num at h'

theorem bound : ∀ i ∈ allSlots, OrdGe o (x i) (scale 0 i) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · rw [Tame.scale_fixed h]; exact s.fixed i h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [scale] using OrdGe.of_eq s.oh
    · simpa [scale] using s.gu
    · simpa [scale] using s.gv
    · simpa [scale] using OrdGe.of_eq s.oj
    · simpa [scale] using s.epos.ge
    · simpa [scale] using s.fpos.ge

theorem shifted_bound (he : OrdGe o (x 48) t) (hf : OrdGe o (x 49) t) :
    ∀ i ∈ shiftedUV, OrdGe o (x i) (scale t i) := by
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · rw [Tame.scale_fixed h]; exact s.fixed i h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simpa [scale] using OrdGe.of_eq s.oh
    · simpa [scale] using OrdGe.of_eq s.oj
    · simpa [scale] using he
    · simpa [scale] using hf

omit s in
theorem pn_val : Gives x pn (x 40 + x 47*N x) :=
  (var x 40).add ((var x 47).mul ((var x 2).mul (var x 1).square))

theorem u_rule : centerU.Holds x := by
  simp only [Rule.Holds, centerU, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Int.cast_one, one_mul]
  have he : x 47 + -(x 40*x 44) + x 48 = x 45 := by rw [s.p,s.h,s.e,E,s.u]; ring
  rw [← he]
  exact ((var x 47).add ((var x 40).mul (var x 44)).neg).add (var x 48)

theorem v_rule : centerV.Holds x := by
  simp only [Rule.Holds, centerV, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Int.cast_one, one_mul]
  have he : x 47 + -((2:ℤ) * ((x 40 + x 47*N x)*x 44)) + x 49 = x 46 := by
    rw [s.p,s.h,s.f,F,N₁,s.vel]; push_cast; ring
  rw [← he]
  exact ((var x 47).add ((num x 2).mul ((pn_val (x := x)).mul (var x 44))).neg).add (var x 49)

theorem j_rule : unitJ.Holds x := by
  simpa [Rule.Holds, unitJ, ← pow_two, s.j] using! num x (-1)

theorem shifted_U (p : Packed) : Gives x (translateU p) (val x (keep p throughTwo)) := by
  apply Gives.rewriteAll (fun _ => rfl)
  intro r hr
  simp at hr
  exact hr.symm ▸ s.u_rule

theorem shifted_V (p : Packed) : Gives x (translateV p) (val x (keep p throughTwo)) := by
  apply Gives.rewriteAll (fun _ => rfl)
  intro r hr
  simp at hr
  exact hr.symm ▸ s.v_rule

theorem short_val (p : Packed) : Gives x (short p) (val x (keep p affinePart)) := by
  apply Gives.rewriteAll (fun _ => rfl)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have : r = unitJ ∨ r = Frame.rk ∨ r = Frame.rn := by tauto
  rcases this with rfl | rfl | rfl
  · exact s.j_rule
  · exact s.args_val _ (by simp [Frame.args])
  · exact s.args_val _ (by simp [Frame.args])

theorem difference (ht : 0 < t) (ht' : t ≤ 2)
    (he : OrdGe o (x 48) t) (hf : OrdGe o (x 49) t)
    (hc : agree p q = true) {a b : K} (ha : Gives x p a) (hb : Gives x q b) :
    Higher o (a - b) t := by
  simp only [agree, Bool.and_eq_true] at hc
  have h₀ : ∀ d n : ℕ, throughTwo d n = false → t < (d : ℚ) + n*0 := by
    intro d n hd
    have h : 2 < d := lt_of_not_ge fun h => by
      rw [throughTwo, Nat.ble_eq.mpr h] at hd; contradiction
    simpa using ht'.trans_lt (show (2:ℚ) < d by exact_mod_cast h)
  have h₁ := truncate s.order s.ints s.bound hc.1.1.1 h₀
  have h₂ := truncate s.order s.ints s.bound hc.1.1.2 h₀
  have h₃ := truncate (r := t) s.order s.ints (s.shifted_bound he hf) hc.1.2
    (test := affinePart) (by
      intro d n h
      have hdn : 2 < d + 2*n := lt_of_not_ge fun hi => by
        rw [affinePart, Nat.ble_eq.mpr hi] at h; contradiction
      rcases n with _ | n
      · have h' : (2 : ℚ) < d := by exact_mod_cast (show 2 < d by omega)
        simpa using ht'.trans_lt h'
      · rcases n with _ | n
        · have h' : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
          simpa using h'
        · have h' : (0 : ℚ) ≤ d := by positivity
          push_cast
          nlinarith [show (0 : ℚ) ≤ n by positivity])
  rw [ha (accepts_ok hc.1.1.1)] at h₁
  rw [s.shifted_U _ (accepts_ok hc.1.1.2)] at h₂
  rw [s.shifted_V _ (accepts_ok hc.1.2), (s.short_val _).checked hb hc.2] at h₃
  simpa only [sub_add_sub_cancel] using (h₁.add s.order h₂).add s.order h₃

end Signed

end

end QS.ActiveClock.Torsion
