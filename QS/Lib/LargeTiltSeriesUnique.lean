module

public import QS.Lib.LargeTiltSeriesRows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Comparison in half-units. At a first disagreement the difference of the
Euler equations is the linear system at the origin. Its free slots are
a₁, u₂, v₂, b₄, y₄, b₇ and w₁₀. Pressure removes the first one.
-/

@[expose] public section

namespace QS.LargeTilt.Series

open PowerSeries

noncomputable section

variable {K : Type} [Field K] {n : ℕ}

def Flow (z : Axis → PowerSeries K) (n : ℕ) : Prop :=
  ∀ i, (mass i : K) * n * coeff n (z i) = -2 * coeff n ((Form.rhs i).val z)

def Center (z : Axis → PowerSeries K) (d h : K) : Prop :=
  ∀ i, constantCoeff (z i) = origin d h i

def Slots (z t : Axis → PowerSeries K) : Prop :=
  coeff 2 (z .u) = coeff 2 (t .u) ∧ coeff 2 (z .v) = coeff 2 (t .v) ∧
  coeff 4 (z .b) = coeff 4 (t .b) ∧ coeff 4 (z .y) = coeff 4 (t .y) ∧
  coeff 7 (z .b) = coeff 7 (t .b) ∧ coeff 10 (z .w) = coeff 10 (t .w)

namespace Contact

/-- If all earlier coefficients vanish, multiplication sees only the
constant term of the other factor. -/
theorem first_mul {f : PowerSeries K} (hg : ∀ i < n, coeff i f = 0)
    (g : PowerSeries K) : coeff n (f*g) = coeff n f * constantCoeff g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · rw [coeff_zero_eq_constantCoeff]
  rintro ⟨i,j⟩ hij hn
  simp only [Finset.mem_antidiagonal] at hij
  rw [hg i (by by_contra! hi; apply hn; ext <;> simp <;> omega), zero_mul]

end Contact

structure Contact (n : ℕ) (f g : PowerSeries K) (a b : K) : Prop where
  left : constantCoeff f = a
  right : constantCoeff g = a
  low : ∀ i < n, coeff i f = coeff i g
  top : coeff n (f-g) = b

namespace Contact

variable {f g F G : PowerSeries K} {a b c d : K}

theorem neg (p : Contact n f g a b) : Contact n (-f) (-g) (-a) (-b) := by
  refine ⟨by rw [map_neg, p.left], by rw [map_neg, p.right],
    fun i hi => by rw [map_neg, map_neg, p.low i hi], ?_⟩
  rw [show -f - -g = -(f-g) by ring, map_neg, p.top]

theorem add (p : Contact n f g a b) (q : Contact n F G c d) :
    Contact n (f+F) (g+G) (a+c) (b+d) := by
  refine ⟨by rw [map_add, p.left, q.left], by rw [map_add, p.right, q.right],
    fun i hi => by rw [map_add, map_add, p.low i hi, q.low i hi], ?_⟩
  rw [show f+F-(g+G) = (f-g)+(F-G) by ring, map_add, p.top, q.top]

theorem sub (p : Contact n f g a b) (q : Contact n F G c d) :
    Contact n (f-F) (g-G) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

theorem mul (p : Contact n f g a b) (q : Contact n F G c d) :
    Contact n (f*F) (g*G) (a*c) (b*c+a*d) := by
  refine ⟨by rw [map_mul, p.left, q.left], by rw [map_mul, p.right, q.right], ?_, ?_⟩
  · intro i hi
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨j,k⟩ hj
    simp only [Finset.mem_antidiagonal] at hj
    rw [p.low j (by omega), q.low k (by omega)]
  · have l : ∀ i < n, coeff i (f-g) = 0 := fun i hi => by rw [map_sub, p.low i hi, sub_self]
    have r : ∀ i < n, coeff i (F-G) = 0 := fun i hi => by rw [map_sub, q.low i hi, sub_self]
    rw [show f*F-g*G = (f-g)*F+(F-G)*g by ring, map_add, first_mul l, first_mul r,
      p.top, q.top, q.left, p.right, mul_comm d a]

theorem pow (p : Contact n f g a b) (k : ℕ) :
    Contact n (f^k) (g^k) (a^k) (k * a^(k-1) * b) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨map_one _, map_one _, fun _ _ => rfl, by rw [sub_self, map_zero]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, Nat.cast_succ, Nat.add_sub_cancel]
    convert ih.mul p using 1
    cases k <;> simp [pow_succ]; ring

end Contact

namespace Form

def lin (q e : Axis → K) : Form → K
  | .x i => e i
  | .c _ => 0
  | .neg p => -p.lin q e
  | .add p r => p.lin q e + r.lin q e
  | .sub p r => p.lin q e - r.lin q e
  | .mul p r => p.lin q e * r.val q + p.val q * r.lin q e
  | .pow p k => k * p.val q ^ (k-1) * p.lin q e

theorem contact {z t : Axis → PowerSeries K} {q e : Axis → K}
    (h : ∀ i, Contact n (z i) (t i) (q i) (e i)) (p : Form) :
    Contact n (p.val z) (p.val t) (p.val q) (p.lin q e) := by
  induction p with
  | x i => exact h i
  | c k => exact ⟨map_natCast _ _, map_natCast _ _, fun _ _ => rfl, by simp [val, lin]⟩
  | neg _ ih => exact ih.neg
  | add _ _ hp hr => exact hp.add hr
  | sub _ _ hp hr => exact hp.sub hr
  | mul _ _ hp hr => exact hp.mul hr
  | pow _ k ih => exact ih.pow k

end Form

/-- Difference equations for the first index at which two arcs may differ. -/
def Indicial (d h : K) (n : ℕ) (e : Axis → K) : Prop :=
  ∀ i, (mass i : K) * n * e i = -2 * (Form.rhs i).lin (origin d h) e

variable {z t : Axis → PowerSeries K} {d h : K}

theorem compareFlow (cz : Center z d h) (ct : Center t d h)
    (fz : Flow z n) (ft : Flow t n) (low : ∀ i < n, ∀ k, coeff i (z k) = coeff i (t k)) :
    Indicial d h n (fun k => coeff n (z k - t k)) := by
  have hc : ∀ i, Contact n (z i) (t i) (origin d h i) (coeff n (z i - t i)) :=
    fun i => ⟨cz i, ct i, fun j hj => low j hj i, rfl⟩
  intro i
  dsimp only
  rw [← (Form.contact hc (Form.rhs i)).top, map_sub, map_sub, mul_sub, mul_sub, fz i, ft i]

theorem Indicial.solve [CharZero K] {e : Axis → K} (f : Indicial d h n e) (hn : 0 < n)
    (pa : e .u = 0 → e .y = 0 → e .w = 0 → n = 1 → e .a = 0)
    (pu : n = 2 → e .u = 0) (pv : n = 2 → e .v = 0)
    (pb : n = 4 → e .b = 0) (py : n = 4 → e .y = 0)
    (pj : n = 7 → e .b = 0) (pw : n = 10 → e .w = 0) :
    ∀ i, e i = 0 := by
  have hu := f .u
  have hv := f .v
  have ha := f .a
  have hb := f .b
  have hs := f .s
  have hy := f .y
  have hw := f .w
  have hd := f .d
  have hh := f .h
  simp only [mass, Form.rhs, Form.spin, Form.radial, Form.lin, Form.val, origin, Nat.cast_one,
    Nat.cast_ofNat, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
    one_mul, neg_mul, neg_zero] at hu hv ha hb hs hy hw hd hh
  have xu : e .u = 0 := by
    by_cases q : n = 2
    · exact pu q
    apply (mul_eq_zero.mp (show ((n:K)-2)*e .u = 0 by linear_combination hu)).resolve_left
    exact sub_ne_zero.mpr (by exact_mod_cast q)
  have xv : e .v = 0 := by
    by_cases q : n = 2
    · exact pv q
    apply (mul_eq_zero.mp (show ((n:K)-2)*e .v = 0 by linear_combination hv)).resolve_left
    exact sub_ne_zero.mpr (by exact_mod_cast q)
  have xy : e .y = 0 := by
    by_cases q : n = 4
    · exact py q
    apply (mul_eq_zero.mp (show ((n:K)-4)*e .y = 0 by linear_combination hy)).resolve_left
    exact sub_ne_zero.mpr (by exact_mod_cast q)
  have xw : e .w = 0 := by
    by_cases q : n = 10
    · exact pw q
    apply (mul_eq_zero.mp (show ((n:K)-10)*e .w = 0 by linear_combination hw)).resolve_left
    exact sub_ne_zero.mpr (by exact_mod_cast q)
  have xa : e .a = 0 := by
    by_cases q : n = 1
    · exact pa xu xy xw q
    rw [xu, xy] at ha
    apply (mul_eq_zero.mp (show ((n:K)-1)*e .a = 0 by linear_combination ha / 8)).resolve_left
    exact sub_ne_zero.mpr (by exact_mod_cast q)
  have xb : e .b = 0 := by
    by_cases r : n = 4
    · exact pb r
    by_cases q : n = 7
    · exact pj q
    rw [xv] at hs
    have H : ((n:K)-4)*(n-7)*e .b = 0 := by
      linear_combination ((n:K)-9) * hb - hs / 16
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero
      (sub_ne_zero.mpr (by exact_mod_cast r)) (sub_ne_zero.mpr (by exact_mod_cast q)))
  have xs : e .s = 0 := by rw [xb] at hb; linear_combination hb / 2
  have nz : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro i
  cases i <;> first | assumption | exact (mul_eq_zero.mp hd).resolve_left nz |
    exact (mul_eq_zero.mp hh).resolve_left nz

-- All terms of degree ≥ 2 in the 101-term residual have zero linear part.
set_option maxHeartbeats 1300000 in
theorem lin_residual (d h : K) (e : Axis → K) :
    Form.residual.lin (origin d h) e =
      -360*(e .u + e .a) + 30*d*e .y - 12*e .w := by
  simp only [Form.residual, Form.lin, Form.val, origin, zero_mul, mul_zero, zero_add, add_zero,
    zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_sub, sub_zero, neg_zero, Nat.cast_ofNat]
  ring

/-- Either equal first pressure coefficients or a prescribed first radial
coefficient suffices. The latter is convenient for explicit model arcs. -/
theorem unique [CharZero K] (cz : Center z d h) (ct : Center t d h)
    (slots : Slots z t)
    (first : coeff 1 (z .a) = coeff 1 (t .a) ∨
      coeff 1 (Form.residual.val z) = coeff 1 (Form.residual.val t))
    (fz : ∀ i ≤ n, Flow z i) (ft : ∀ i ≤ n, Flow t i) :
    ∀ k, coeff n (z k) = coeff n (t k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      intro i
      rw [coeff_zero_eq_constantCoeff, cz i, ct i]
    have low : ∀ i < n, ∀ k, coeff i (z k) = coeff i (t k) :=
      fun i hi => ih i hi (fun j hj => fz j (hj.trans hi.le)) (fun j hj => ft j (hj.trans hi.le))
    have f := compareFlow cz ct (fz n le_rfl) (ft n le_rfl) low
    intro k
    rw [← sub_eq_zero, ← map_sub]
    apply f.solve (Nat.pos_of_ne_zero hn) _ _ _ _ _ _ _ k
    · intro u y w h1
      subst n
      rcases first with he|he
      · rw [map_sub, he, sub_self]
      have hc : ∀ i, Contact 1 (z i) (t i) (origin d h i) (coeff 1 (z i - t i)) :=
        fun i => ⟨cz i, ct i, fun j hj => low j hj i, rfl⟩
      have hh := (Form.contact hc Form.residual).top
      rw [lin_residual, map_sub, he, sub_self] at hh
      rw [u, y, w] at hh
      linear_combination hh / 360
    all_goals
      intro hq
      subst n
      rw [map_sub, sub_eq_zero]
      rcases slots with ⟨_,_,_,_,_,_⟩
      assumption

theorem flow_of_laws {p : Frame (PowerSeries K)} {w : PowerSeries K}
    (hu : law p.u ((p.a-1)*p.u-p.b*p.v) 1)
    (hv : law p.v ((p.a-1)*p.v+p.b*p.u) 1)
    (ha : law p.a (p.radial (C d)) 8)
    (hb : law p.b (p.s-p.b) 1)
    (hs : law p.s (p.spin (C d)) 32)
    (hy : law p.y (2*(p.u-1-p.a)*p.y) 1)
    (hw : law w ((4*p.u-5-2*p.a)*w) 1) (h : K) (n : ℕ) :
    Flow (point p (C d) (C h) w) n := by
  intro i
  cases i
  · simpa only [mass, Form.rhs, Form.val, point, Nat.cast_one] using hu n
  · simpa only [mass, Form.rhs, Form.val, point, Nat.cast_one] using hv n
  · rw [Form.rhs, Form.val_radial]; exact ha n
  · exact hb n
  · rw [Form.rhs, Form.val_spin]; exact hs n
  · simpa only [mass, Form.rhs, Form.val, point, Nat.cast_ofNat, Nat.cast_one] using hy n
  · simpa only [mass, Form.rhs, Form.val, point, Nat.cast_ofNat, Nat.cast_one] using hw n
  all_goals
    cases n <;> simp [mass, Form.rhs, Form.val, point, coeff_C]

variable {p : Frame (PowerSeries K)} {w : PowerSeries K}

theorem centered (sol : Solution p d h w) :
    Center (point p (C d) (C h) w) d h := by
  intro i
  cases i <;> simp only [point, origin, constantCoeff_C]
  all_goals rw [← coeff_zero_eq_constantCoeff]
  all_goals first | exact sol.w₀ | exact sol.zero _ (by simp [Frame.coords])

theorem flows (sol : Solution p d h w) (n : ℕ) :
    Flow (point p (C d) (C h) w) n :=
  flow_of_laws sol.du sol.dv sol.da sol.db sol.ds sol.dy sol.dw h n

end
end QS.LargeTilt.Series
