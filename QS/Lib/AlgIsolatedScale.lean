module

public import QS.Lib.AlgIsolatedSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Choose the two scales and prove the bounds for every jet before
specializing. The second scale is the largest of x², xa, z and r⁴.
The last entry is external to the differentiation. -/

@[expose] public section

namespace QS.Spin

open MomentField RankTransverse.V IsLocalRing PowerSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
  {w : Chart F} {f g r t : F} {n m : ℕ}

omit [CharZero F] in
private theorem choose (w : Chart F) (s : Finset F) (h : ∃ f ∈ s, f ≠ 0) :
    ∃ r ∈ s, r ≠ 0 ∧ ∀ f ∈ s, OrdGe w.o f (w.o r) := by
  classical
  have hn : (s.filter (· ≠ 0)).Nonempty := by
    obtain ⟨f,hf,he⟩ := h
    exact ⟨f,Finset.mem_filter.mpr ⟨hf,he⟩⟩
  obtain ⟨r,hr,b⟩ := Finset.exists_min_image _ w.o hn
  obtain ⟨hr,ne⟩ := Finset.mem_filter.mp hr
  refine ⟨r,hr,ne,fun f hf => ?_⟩
  by_cases e : f = 0
  · exact .inl e
  exact .inr (b _ (Finset.mem_filter.mpr ⟨hf,e⟩))

structure Scale (w : Chart F) (r : F) : Prop where
  rows : Rows w
  point : Point w
  ne : r ≠ 0
  pos : 0 < w.o r
  x : OrdGe w.o w.x (w.o r)
  u : OrdGe w.o w.u (w.o r)
  a : OrdGe w.o w.a (w.o r)
  b : OrdGe w.o w.b (w.o r)
  s : OrdGe w.o w.s (w.o r)
  z : OrdGe w.o w.z (w.o r)

namespace Scale

variable (q : Scale w r)
include q

omit [CharZero F] in
theorem bound (h : Form w n f) : OrdGe w.o f (n*w.o r) := by
  induction h with
  | slow h _ _ => simpa only [Nat.cast_zero,zero_mul] using h
  | guard =>
    have t := Rows.guard_unit q.point
    exact .of_eq (by rw [w.v.inv t.1,t.2]; simp)
  | x => simpa using q.x
  | u => simpa using q.u
  | a => simpa using q.a
  | b => simpa using q.b
  | s => simpa using q.s
  | z => simpa using q.z
  | add _ _ e g => exact w.v.ge_add e g
  | sub _ _ e g => exact w.v.ge_sub e g
  | mul _ _ e g => rw [Nat.cast_add,add_mul]; exact w.v.ge_mul e g
  | mono _ l e => exact e.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) q.pos.le)

theorem jets (h : Form w n f) (i : ℕ) : OrdGe w.o (w.D^[i] f) ((n+i:ℕ)*w.o r) := by
  apply q.bound
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact q.rows.diff q.point ih

theorem realize (h : Form w n f) : ∃ a, Lead w r 1 n f a := by
  apply Lead.exists_of one_ne_zero q.ne
  intro i
  rw [w.v.one,zero_add]
  exact q.jets h i

theorem drop (h : Form w (n+1) f) : Lead w r 1 n f 0 := by
  intro i
  rw [iterate_derivative_zero,map_zero,one_mul]
  apply Value.small
  have e := w.v.ge_div (q.jets h i) (pow_ne_zero (n+i) q.ne)
  refine ⟨_,?_,e⟩
  rw [w.v.pow q.ne]
  push_cast
  linarith [q.pos]

omit [CharZero F] in
theorem smaller (h : Form w 2 r) : False := by
  have t := (q.bound h).resolve_left q.ne
  norm_num at t
  linarith [q.pos]

end Scale

theorem scale (p : Point w) (h : Rows w) :
    ∃ r, Scale w r ∧ (r = w.x ∨ r = w.u ∨ r = w.a) := by
  classical
  obtain ⟨r,hr,hn,hb⟩ := choose w {w.x,w.u,w.a,w.b,w.s,w.z} ⟨w.z,by simp,p.ne⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  have pr : Higher w.o r 0 := by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p.x
    · exact p.u
    · exact p.a
    · exact p.b
    · exact p.s
    exact p.z
  have q : Scale w r := ⟨h,p,hn,pr.lt hn,hb _ (by simp),hb _ (by simp),hb _ (by simp),
    hb _ (by simp),hb _ (by simp),hb _ (by simp)⟩
  refine ⟨r,q,?_⟩
  rcases hr with hx|hu|ha|rfl|rfl|rfl
  · exact .inl hx
  · exact .inr (.inl hu)
  · exact .inr (.inr ha)
  · exact (q.smaller h.b₂).elim
  · exact (q.smaller (h.s₂ p)).elim
  exact (q.smaller (h.z₂ p)).elim

/-- Linear system at the finer scale. Each coefficient of x², xa
and z in their derivatives has degree at least one. -/
structure Linear (w : Chart F) where
  c : F
  e : F
  dx : w.D w.x = (w.x-w.a-w.b*w.u)*w.x + (2+w.z*c)*w.z
  da : 2*w.D w.a = w.x*w.u+(w.x+4*w.u-6*w.a-2*w.b*w.u)*w.a + (3+e)*w.z
  hc : Form w 0 c
  he : Form w 2 e

theorem Scale.linear (q : Scale w r) : Nonempty (Linear w) := by
  obtain ⟨c,hc,dx⟩ := q.rows.dx
  obtain ⟨e,he,da⟩ := q.rows.da 2 (by decide) le_rfl q.rows.b₂
    (q.rows.s₂ q.point) (q.rows.z₂ q.point)
  exact ⟨⟨c,e,by rw [dx]; ring,by rw [da,firstA]; ring,hc,he⟩⟩

namespace Linear

variable (h : Linear w)
include h

omit [CharZero F] in
theorem dl : w.D (w.x^2) = 2*(w.x-w.a-w.b*w.u)*w.x^2 + 2*w.x*(2+w.z*h.c)*w.z := by
  rw [w.d.sq,h.dx]; ring

omit [CharZero F] in
theorem dp : 2*w.D (w.x*w.a) = w.u*w.x^2 +
    (3*w.x+4*w.u-8*w.a-4*w.b*w.u)*(w.x*w.a) +
    (2*w.a*(2+w.z*h.c)+w.x*(3+h.e))*w.z := by
  rw [w.d.mul,h.dx]
  linear_combination w.x*h.da

end Linear

inductive Fine (w : Chart F) : ℕ → F → Prop
  | l : Fine w 0 (w.x^2)
  | p : Fine w 0 (w.x*w.a)
  | z : Fine w 0 w.z
  | add {n : ℕ} {f g : F} : Fine w n f → Fine w n g → Fine w n (f+g)
  | mul {m n : ℕ} {f g : F} : Form w m f → Fine w n g → Fine w (m+n) (f*g)

structure Finer (w : Chart F) (r t : F) : Prop extends Scale w r where
  nt : t ≠ 0
  l₀ : OrdGe w.o (w.x^2) (w.o t)
  p₀ : OrdGe w.o (w.x*w.a) (w.o t)
  z₀ : OrdGe w.o w.z (w.o t)
  m₀ : OrdGe w.o (r^4) (w.o t)

omit [CharZero F] in
theorem Scale.finer (q : Scale w r) :
    ∃ t, Finer w r t ∧ (t = w.x^2 ∨ t = w.x*w.a ∨ t = w.z ∨ t = r^4) := by
  classical
  obtain ⟨t,ht,hn,b⟩ := choose w {w.x^2,w.x*w.a,w.z,r^4} ⟨r^4,by simp,pow_ne_zero _ q.ne⟩
  exact ⟨t,⟨q,hn,b _ (by simp),b _ (by simp),b _ (by simp),b _ (by simp)⟩,by simpa using ht⟩

theorem Fine.diff (q : Scale w r) (v : Fine w n f) : Fine w (n+1) (w.D f) := by
  obtain ⟨h⟩ := q.linear
  have bu := (Form.b.mul (Form.u (w := w))).mono (show 1 ≤ 2 by decide)
  have c := (Form.num 2).add ((Form.z.mul h.hc).mono (by decide))
  induction v with
  | l =>
    rw [h.dl]
    exact .add (Fine.mul (m := 1) (n := 0) ((Form.num 2).mul ((Form.x.sub .a).sub bu)) .l)
      (Fine.mul (m := 1) (n := 0) (((Form.num 2).mul .x).mul c) .z)
  | p =>
    have hb : Form w 1 (3*w.x+4*w.u-8*w.a-4*w.b*w.u) :=
      ((((Form.num 3).mul .x).add ((Form.num 4).mul .u)).sub ((Form.num 8).mul .a)).sub
        ((((Form.num 4).mul .b).mul .u).mono (by decide))
    have d := (((Form.num 2).mul .a).mul c).add
      (Form.x.mul ((Form.num 3).add (h.he.mono (by decide))))
    have h' : Fine w 1 (2*w.D (w.x*w.a)) := by
      rw [h.dp]
      exact .add (.add (.mul .u .l) (.mul hb .p)) (.mul d .z)
    have ht := Fine.mul ((Form.one (w := w)).div 2) h'
    rwa [one_div,inv_mul_cancel_left₀ two_ne_zero] at ht
  | z =>
    rw [q.rows.dz]
    exact Fine.mul (m := 1) (n := 0) ((((Form.num 2).mul .x).sub ((Form.num 2).mul .u)).sub .a |>.sub bu) .z
  | add _ _ e g => rw [w.d.add]; exact e.add g
  | @mul i j f g hf hg ih =>
    rw [w.d.mul]
    have e := Fine.mul (q.rows.diff q.point hf) hg
    rw [Nat.add_right_comm] at e
    exact .add e (Fine.mul (m := i) (n := j+1) hf ih)

omit [CharZero F] in
theorem Finer.bound (q : Finer w r t) (v : Fine w n f) :
    OrdGe w.o f (w.o t+n*w.o r) := by
  induction v with
  | l => simpa using q.l₀
  | p => simpa using q.p₀
  | z => simpa using q.z₀
  | add _ _ e g => exact w.v.ge_add e g
  | mul hf _ e =>
    rw [Nat.cast_add,add_mul,← add_assoc,add_comm (w.o t),add_assoc]
    exact w.v.ge_mul (q.toScale.bound hf) e

theorem Finer.realize (q : Finer w r t) (v : Fine w 0 f) : ∃ a, Lead w r t 0 f a := by
  apply Lead.exists_of q.nt q.ne
  intro i
  apply q.bound
  induction i with
  | zero => exact v
  | succ i ih => rw [Function.iterate_succ_apply']; exact Fine.diff q.toScale ih

end
end QS.Spin
