module

public import QS.Proofs.ZeroJoinHighParameter

/-! The first-order identities for normalized modes hold exactly in the
quotient. Multiplication by a coefficient requires rotation invariance,
which is kept separate from the coefficient's regularity. -/

@[expose] public section

namespace QS.Meridian.High

open Filter Topology Set Fixed
open scoped ContDiff

noncomputable section
structure Modes (b : Plane) where
  n : ℕ → ℤ
  hn : ∀ j, n j ≠ 0
  t : b.meter.Parameter
  frequency : b.Rep (t.scale.l^2) (fun j _ => freq (n j))

namespace Modes

variable {b : Plane} (m : Modes b)

def family (g : E3 → ℝ) (j : ℕ) := coeff b.f (m.n j) (b.b.F j) g

structure Image (x : b.Q) (g : E3 → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g b.U
  rep : b.Rep x (m.family g)

variable {m} {x y : b.Q} {g k : E3 → ℝ}

theorem Image.congr (h : m.Image x g) (e : EqOn g k b.U) : m.Image x k :=
  ⟨h.smooth.congr e.symm,h.rep.congr (fun _ _ hz => coeff_congr b.reg hz e)⟩

theorem Image.eq (h : m.Image x g) (h' : m.Image y k) (e : EqOn g k b.U) :
    x = y := (h.congr e).rep.unique h'.rep

theorem Image.add (h : m.Image x g) (h' : m.Image y k) : m.Image (x+y) (g+k) :=
  ⟨h.smooth.add h'.smooth,(h.rep.add h'.rep).congr (fun _ _ hz =>
    (coeff_add b.reg hz h.smooth h'.smooth).symm)⟩

theorem Image.mul (h : m.Image x g) (hy : b.Coeff y k)
    (hi : ∀ z ∈ b.U, ∀ φ, k (rotatePoint b.f.o b.f.e φ z) = k z) :
    m.Image (y*x) (k*g) :=
  ⟨hy.smooth.mul h.smooth,(hy.rep.mul h.rep).congr (fun _ _ hz =>
    (coeff_mul (hi _ hz)).symm)⟩

theorem Image.neg (h : m.Image x g) : m.Image (-x) (-g) := by
  simpa only [neg_mul,one_mul] using h.mul Plane.Coeff.one.neg (by intros; rfl)

theorem Image.sub (h : m.Image x g) (h' : m.Image y k) : m.Image (x-y) (g-k) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Image.step (h : m.Image x g) (i) :
    m.Image (b.meter.dq.d i x) (along (b.W i) g) :=
  ⟨b.reg.smooth_along (b.smooth i) h.smooth,
    (h.rep.deriv i).congr (fun _ _ hz => coeff_dir b.reg h.smooth hz (b.equiv hz i))⟩

theorem Image.X (h : m.Image x g) : m.Image (b.meter.dq.d true x) (along b.f.X g) :=
  h.step true

theorem Image.R (h : m.Image x g) : m.Image (m.t.scale.l^2*x) (along b.f.R g) :=
  ⟨b.reg.smooth_along b.f.smooth_R.contDiffOn h.smooth,
    (m.frequency.mul h.rep).congr (fun j _ hz => (coeff_R b.reg h.smooth hz (m.hn j)).symm)⟩

theorem Image.P (h : m.Image x g) (hw : b.Coeff y b.f.pitch) :
    m.Image (b.meter.dq.d false x + y*(m.t.scale.l^2*x)) (along b.f.P g) :=
  ((h.step false).add (h.R.mul hw (fun _ hx => b.reg.inv_pitch hx))).congr (fun z _ => (along_P b.f g z).symm)

end Modes

/-- Source estimates for a family of normalized modes on a sequence of slabs. -/
structure Sample where
  b : Plane
  S : Set E3
  C : Set E3
  D : ℝ → Set E3
  v : E3 → E3
  H : E3 → ℝ
  B : E3 → E3
  Ψ : E3 → ℝ
  data : Inputs b.f S C b.U D v B Ψ H
  inv : ∀ ε, ∀ x ∈ D ε, ∀ φ, rotatePoint b.f.o b.f.e φ x ∈ D ε
  ε : ℕ → ℝ
  mem : ∀ j, b.x j ∈ D (ε j)
  small : Tendsto ε atTop (𝓝[>] 0)
  amp : ∀ j, b.b.F j = amplitude D v (ε j)

namespace Sample

variable (s : Sample)

def Test (a : ℝ) (g : E3 → ℝ) := Controlled s.b.U s.D (amplitude s.D s.v) a g

def values (n : ℕ → ℤ) (g : E3 → ℝ) (j : ℕ) :=
  coeff s.b.f (n j) (s.b.b.F j) g (s.b.x j)

theorem val_bound {a d : ℝ} {g : E3 → ℝ} (n : ℕ → ℤ) (hg : s.Test a g)
    (hd : -1 < d) (hda : d+1 < a) : s.b.b.At d (s.values n g) := by
  obtain ⟨q,h₁,h₂⟩ := exists_between hda
  obtain ⟨L,hL,he⟩ := hg.bound q (by linarith) h₂
  apply Size.At.const (a := q-1) (L := L) _ (by linarith)
  filter_upwards [s.small.eventually he] with j hj
  have hmode : ‖s.b.f.mode g (s.b.x j) (n j)‖ ≤ L * s.b.b.F j ^ q := by
    rw [s.amp]
    exact norm_fourierCoeffOn_le (h := fun φ => (g (rotatePoint s.b.f.o s.b.f.e φ (s.b.x j)) : ℂ))
      (fun φ _ => by rw [Complex.norm_real]; exact hj _ (s.inv _ _ (s.mem j) φ)) _
  have hp := s.b.b.pos j
  rw [values,coeff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,
    Real.rpow_sub hp,Real.rpow_one,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  exact hmode

theorem mod {g : E3 → ℝ} (n : ℕ → ℤ) (hg : s.Test 1 g) :
    s.b.b.Mod (s.values n g) := by
  intro d hd
  exact (s.val_bound (d := -min d (1/2)) n hg (by linarith [min_le_right d (1/2)])
    (by linarith [lt_min hd (show (0:ℝ) < 1/2 by norm_num)])).weaken
    (neg_le_neg (min_le_left _ _))

theorem tiny {g : E3 → ℝ} (n : ℕ → ℤ) (hg : s.Test 2 g) :
    s.b.b.Tiny (s.values n g) :=
  ⟨1/2,by norm_num,s.val_bound n hg (by norm_num) (by norm_num)⟩

variable (m : Modes s.b)

private def classOf (a : ℝ) (u : ℕ → E3 → ℂ) : Prop :=
  ∃ g, s.Test a g ∧ u = m.family g

private theorem closed (a : ℝ) :
    ∀ i v, s.classOf m a v → ∃ u, s.classOf m a u ∧
      ∀ j, EqOn (dir (s.b.W i) (v j)) (u j) s.b.U := by
  rintro i v ⟨g,hg,rfl⟩
  exact ⟨_,⟨_,hg.directional s.data.slabs s.data.estimates.rapid (s.b.smooth i),rfl⟩,
    fun _ _ hz => coeff_dir s.b.reg hg.smooth hz (s.b.equiv hz i)⟩

theorem image {g : E3 → ℝ} (hg : s.Test 1 g) : ∃ x, m.Image x g := by
  apply Exists.imp (fun _ h => ⟨hg.smooth,h⟩) (Plane.of_collection (b := s.b) (f := m.family g)
    (s.classOf m 1) ?_ ?_ (s.closed m 1) ⟨g,hg,rfl⟩)
  · rintro v ⟨k,hk,rfl⟩ j; exact smooth_coeff s.b.reg hk.smooth _ _
  · rintro v ⟨k,hk,rfl⟩; exact s.mod _ hk

theorem error {g : E3 → ℝ} (hg : s.Test 2 g) : m.Image 0 g := by
  have h' : s.Test 1 g := ⟨hg.smooth,fun d hd h => hg.bound d hd (by linarith)⟩
  obtain ⟨x,hx⟩ := s.image m h'
  have hz := hx.rep.zero_of_collection (s.classOf m 2)
    (fun _ h => by obtain ⟨k,hk,rfl⟩ := h; exact s.tiny _ hk)
    (s.closed m 2) ⟨g,hg,rfl⟩
  rwa [hz] at hx

end Sample
end
end QS.Meridian.High
