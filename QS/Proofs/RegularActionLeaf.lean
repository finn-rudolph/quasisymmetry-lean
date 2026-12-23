module

public import QS.Defs.AngularAction
public import QS.Proofs.JointBoozerActionVector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The leafwise construction of `RegularAngularAction` (`statements/RegularAngularAction.md`).

One primitive representation `(X_t, M_t, N_t)` is chosen on every leaf, a sign `ε_t` and the base
angles `U x` with `X_{s x}(U x) = x` (`Setting`). The action vector is `k_t = ε_t (N_t, M_t)`
(`dir`), the profiles are its two Boozer values (`profA`, `profa`), the generator is the frame
field with these values (`gen`), and the action translates the angles: `Φ_v x = X_t(U x + v k_t)`
(`act`). This file proves the parts that need no smoothness in the label: the group law,
freeness with exact period `2π` (Bézout for the coprime pair), invariance of `s` and `|B|`, the
velocity, and the angular description in every primitive representation (through
`angular_description_transfer`). -/

@[expose] public section

namespace QS.RegularAction

open scoped ContDiff
open JointBoozer

/-! ### Boozer values of a constant direction in a chart -/

/-- The value of the first Boozer form on the constant direction `w` of a joint chart. -/
noncomputable def bval (B : E3 → E3) (X : ℝ × ℝ → E3) (w : ℝ × ℝ) : ℝ :=
  rowB B X (1, 0) * w.1 + rowB B X (0, 1) * w.2

/-- The value of the second Boozer form on the constant direction `w` of a joint chart. -/
noncomputable def cval (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3) (w : ℝ × ℝ) : ℝ :=
  rowC B s X (1, 0) * w.1 + rowC B s X (0, 1) * w.2

section Chart

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {X : ℝ × ℝ → E3}

theorem chart_fderiv_val (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X)
    (u w : ℝ × ℝ) : fderiv ℝ X u w = frameField B s (bval B X w) (cval B s X w) (X u) :=
  chart_fderiv hF hX (chart_rows hX).1 (chart_rows hX).2 u w

theorem bval_smul (B : E3 → E3) (X : ℝ × ℝ → E3) (c : ℝ) (w : ℝ × ℝ) :
    bval B X (c • w) = c * bval B X w := by
  simp only [bval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem cval_smul (B : E3 → E3) (s : E3 → ℝ) (X : ℝ × ℝ → E3) (c : ℝ) (w : ℝ × ℝ) :
    cval B s X (c • w) = c * cval B s X w := by
  simp only [cval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Every pair of Boozer values is attained by a constant direction of a joint chart. -/
theorem exists_val (hF : FrameHyp V B s) (hX : IsJointChart (leaf V s t) B s X) (β γ : ℝ) :
    ∃ w : ℝ × ℝ, bval B X w = β ∧ cval B s X w = γ := by
  have hΔ := chart_det_ne_zero hF hX (chart_rows hX).1 (chart_rows hX).2
  simp only [bval, cval]
  generalize rowB B X (1, 0) = bθ at hΔ ⊢
  generalize rowB B X (0, 1) = bφ at hΔ ⊢
  generalize rowC B s X (1, 0) = cθ at hΔ ⊢
  generalize rowC B s X (0, 1) = cφ at hΔ ⊢
  refine ⟨((β * cφ - γ * bφ) / (bθ * cφ - bφ * cθ), (γ * bθ - β * cθ) / (bθ * cφ - bφ * cθ)),
    ?_, ?_⟩
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ]; ring

end Chart

/-! ### Frame fields -/

section Frame

variable {B : E3 → E3} {s : E3 → ℝ} {x : E3}

theorem frameField_smul (c β γ : ℝ) (x : E3) :
    c • frameField B s β γ x = frameField B s (c * β) (c * γ) x := by
  simp only [frameField, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- The Boozer values of a frame field are determined by the vector. -/
theorem frameField_inj (hB : B x ≠ 0) (hBn : inner ℝ (B x) (gradient s x) = 0)
    (hn : gradient s x ≠ 0) {β γ β' γ' : ℝ}
    (h : frameField B s β γ x = frameField B s β' γ' x) : β = β' ∧ γ = γ' := by
  refine ⟨by rw [← inner_frameField (s := s) hB β γ, h, inner_frameField hB], ?_⟩
  have h1 := cross_frameField (s := s) hB hBn β γ
  rw [h, cross_frameField hB hBn] at h1
  by_contra hne
  have : (γ' - γ) • gradient s x = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.1 this with h2 | h2
  · exact hne (by linarith)
  · exact hn h2

theorem frameField_ne_zero (hB : B x ≠ 0) (hBn : inner ℝ (B x) (gradient s x) = 0)
    (hn : gradient s x ≠ 0) {β γ : ℝ} (h : β ≠ 0 ∨ γ ≠ 0) : frameField B s β γ x ≠ 0 := by
  intro h0
  rw [← frameField_zero B s x] at h0
  obtain ⟨h1, h2⟩ := frameField_inj hB hBn hn h0
  rcases h with h | h <;> contradiction

/-- `B = W(|B|², 0)`. -/
theorem field_eq_frameField (hB : B x ≠ 0) : B x = frameField B s (‖B x‖ ^ 2) 0 x := by
  unfold frameField
  rw [zero_smul, add_zero, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hB)),
    one_smul]

/-- `∇s × B = W(0, |B|²)`. -/
theorem crossField_eq_frameField (hB : B x ≠ 0) :
    cross (gradient s x) (B x) = frameField B s 0 (‖B x‖ ^ 2) x := by
  unfold frameField
  rw [zero_smul, zero_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hB)),
    one_smul]

end Frame

/-! ### Coprime pairs -/

theorem pair_ne_zero {M N : ℤ} (h : Nat.Coprime M.natAbs N.natAbs) :
    ((N : ℝ), (M : ℝ)) ≠ 0 := by
  intro h0
  have hN : N = 0 := by have := congrArg Prod.fst h0; simpa using this
  have hM : M = 0 := by have := congrArg Prod.snd h0; simpa using this
  rw [hN, hM] at h
  simp at h

/-- For a coprime pair, `v N` and `v M` are both multiples of `2π` exactly when `v` is. -/
theorem sameAngle_pair_iff {M N : ℤ} (h : Nat.Coprime M.natAbs N.natAbs) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (v : ℝ) :
    (SameAngle (v * (ε * N)) 0 ∧ SameAngle (v * (ε * M)) 0) ↔ SameAngle v 0 := by
  constructor
  · rintro ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩
    obtain ⟨α, β, hαβ⟩ := isCoprime_of_coprime h
    have hαβ' : (α : ℝ) * M + (β : ℝ) * N = 1 := by exact_mod_cast hαβ
    rcases hε with rfl | rfl
    · exact ⟨α * j' + β * j, by push_cast; linear_combination α * hj' + β * hj - v * hαβ'⟩
    · exact ⟨-(α * j' + β * j), by
        push_cast; linear_combination (-α) * hj' + (-β) * hj - v * hαβ'⟩
  · rintro ⟨j, hj⟩
    have hv : v = j * (2 * Real.pi) := by linarith
    rcases hε with rfl | rfl
    · exact ⟨⟨j * N, by rw [hv]; push_cast; ring⟩, ⟨j * M, by rw [hv]; push_cast; ring⟩⟩
    · exact ⟨⟨-(j * N), by rw [hv]; push_cast; ring⟩, ⟨-(j * M), by rw [hv]; push_cast; ring⟩⟩

theorem sameAngle_add_iff (a c : ℝ) : SameAngle (a + c) a ↔ SameAngle c 0 := by
  simp only [SameAngle, add_sub_cancel_left, sub_zero]

/-- A frame field with smooth coefficient functions is smooth. -/
theorem contDiffAt_frameField_fun {B : E3 → E3} {s : E3 → ℝ} {f g : E3 → ℝ} {x : E3}
    {n : WithTop ℕ∞} (hB : ContDiffAt ℝ n B x) (hs : ContDiffAt ℝ (n + 1) s x) (hB0 : B x ≠ 0)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y => frameField B s (f y) (g y) y) x := by
  unfold frameField
  have hN : ContDiffAt ℝ n (fun y => ‖B y‖ ^ 2) x := hB.norm_sq ℝ
  have hNi : ContDiffAt ℝ n (fun y => (‖B y‖ ^ 2)⁻¹) x :=
    hN.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hB0))
  exact hNi.smul ((hf.smul hB).add (hg.smul (contDiffAt_cross (contDiffAt_gradient hs) hB)))

/-! ### The leafwise data -/

/-- The choices behind the action: a primitive representation of every leaf, a sign on every leaf
with smooth signed profiles, and base angles of every point. -/
structure Setting (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (X : ℝ → ℝ × ℝ → E3) (M N : ℝ → ℤ) (ε : ℝ → ℝ) (U : E3 → ℝ × ℝ) : Prop where
  band : IsRegularBand V B p s I
  rep : ∀ t ∈ I, ∃ b : ℝ → ℝ, IsPrimitiveRepresentation (leaf V s t) B s (X t) (M t) (N t) b
  sign : ∀ t ∈ I, ε t = 1 ∨ ε t = -1
  base : ∀ x ∈ V, X (s x) (U x) = x
  pairing_smooth : ContDiffOn ℝ ∞ (fun t => ε t * bval B (X t) ((N t : ℝ), (M t : ℝ))) I
  speed_smooth : ContDiffOn ℝ ∞ (fun t => ε t * cval B s (X t) ((N t : ℝ), (M t : ℝ))) I

/-- The signed action vector `k_t = ε_t (N_t, M_t)` in the chosen chart of the leaf. -/
noncomputable def dir (M N : ℝ → ℤ) (ε : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  ε t • ((N t : ℝ), (M t : ℝ))

/-- The pairing profile `A(t) = b(K)`. -/
noncomputable def profA (B : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (M N : ℝ → ℤ) (ε : ℝ → ℝ)
    (t : ℝ) : ℝ :=
  bval B (X t) (dir M N ε t)

/-- The phase speed profile `a(t) = c(K)`. -/
noncomputable def profa (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℝ → ℤ)
    (ε : ℝ → ℝ) (t : ℝ) : ℝ :=
  cval B s (X t) (dir M N ε t)

/-- The generator `K = W(A(s), a(s))`. -/
noncomputable def gen (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℝ → ℤ)
    (ε : ℝ → ℝ) (x : E3) : E3 :=
  frameField B s (profA B X M N ε (s x)) (profa B s X M N ε (s x)) x

open Classical in
/-- The action: translation by `v k_t` in the chosen chart of the leaf (the identity off `V`). -/
noncomputable def act (V : Set E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℝ → ℤ)
    (ε : ℝ → ℝ) (U : E3 → ℝ × ℝ) (v : ℝ) (x : E3) : E3 :=
  if x ∈ V then X (s x) (U x + v • dir M N ε (s x)) else x

theorem profA_eq (B : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (M N : ℝ → ℤ) (ε : ℝ → ℝ) :
    profA B X M N ε = fun t => ε t * bval B (X t) ((N t : ℝ), (M t : ℝ)) := by
  funext t; simp only [profA, dir, bval_smul]

theorem profa_eq (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℝ → ℤ) (ε : ℝ → ℝ) :
    profa B s X M N ε = fun t => ε t * cval B s (X t) ((N t : ℝ), (M t : ℝ)) := by
  funext t; simp only [profa, dir, cval_smul]

namespace Setting

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℝ → ℤ} {ε : ℝ → ℝ} {U : E3 → ℝ × ℝ}

theorem act_of_mem {x : E3} (hx : x ∈ V) (v : ℝ) :
    act V s X M N ε U v x = X (s x) (U x + v • dir M N ε (s x)) := by
  simp [act, hx]

section

variable (h : Setting V B p s I X M N ε U)
include h

theorem frame : FrameHyp V B s := frameHyp_of_band h.band

theorem mem_I {x : E3} (hx : x ∈ V) : s x ∈ I := by
  rw [← h.band.label.image_eq]; exact ⟨x, hx, rfl⟩

theorem chart {t : ℝ} (ht : t ∈ I) : IsJointChart (leaf V s t) B s (X t) := by
  obtain ⟨b, hb⟩ := h.rep t ht; exact hb.1

theorem coprime {t : ℝ} (ht : t ∈ I) : Nat.Coprime (M t).natAbs (N t).natAbs := by
  obtain ⟨b, hb⟩ := h.rep t ht; exact hb.2.1

theorem chart_mem' {t : ℝ} (ht : t ∈ I) (u : ℝ × ℝ) : X t u ∈ V ∧ s (X t u) = t :=
  chart_mem (h.chart ht) u

theorem pairing_smooth' : ContDiffOn ℝ ∞ (profA B X M N ε) I := by
  rw [profA_eq]; exact h.pairing_smooth

theorem speed_smooth' : ContDiffOn ℝ ∞ (profa B s X M N ε) I := by
  rw [profa_eq]; exact h.speed_smooth

theorem dir_ne_zero {t : ℝ} (ht : t ∈ I) : dir M N ε t ≠ 0 := by
  have hε : ε t ≠ 0 := by rcases h.sign t ht with h1 | h1 <;> rw [h1] <;> norm_num
  exact smul_ne_zero hε (pair_ne_zero (h.coprime ht))

theorem act_chart {t : ℝ} (ht : t ∈ I) (u : ℝ × ℝ) (v : ℝ) :
    act V s X M N ε U v (X t u) = X t (u + v • dir M N ε t) := by
  obtain ⟨hV, hs⟩ := h.chart_mem' ht u
  rw [act_of_mem hV, hs]
  have hb := h.base _ hV
  rw [hs] at hb
  exact chart_eq_add (h.chart ht) hb _

theorem act_mem {x : E3} (hx : x ∈ V) (v : ℝ) :
    act V s X M N ε U v x ∈ V ∧ s (act V s X M N ε U v x) = s x := by
  rw [act_of_mem hx]; exact h.chart_mem' (h.mem_I hx) _

theorem act_zero {x : E3} (hx : x ∈ V) : act V s X M N ε U 0 x = x := by
  rw [act_of_mem hx, zero_smul, add_zero, h.base x hx]

theorem act_add {x : E3} (hx : x ∈ V) (v w : ℝ) :
    act V s X M N ε U (v + w) x = act V s X M N ε U v (act V s X M N ε U w x) := by
  rw [act_of_mem hx w, h.act_chart (h.mem_I hx), act_of_mem hx]
  congr 1
  rw [add_smul]; abel

theorem act_image (v : ℝ) : act V s X M N ε U v '' V = V := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h.act_mem hx v).1
  · intro hy
    refine ⟨act V s X M N ε U (-v) y, (h.act_mem hy (-v)).1, ?_⟩
    rw [← h.act_add hy, add_neg_cancel, h.act_zero hy]

theorem act_free {x : E3} (hx : x ∈ V) (v : ℝ) :
    act V s X M N ε U v x = x ↔ SameAngle v 0 := by
  have ht := h.mem_I hx
  have hb := h.base x hx
  have e : act V s X M N ε U v x = x ↔
      X (s x) (U x + v • dir M N ε (s x)) = X (s x) (U x) := by
    rw [act_of_mem hx, hb]
  rw [e, (h.chart ht).fibers, ← sameAngle_pair_iff (h.coprime ht) (h.sign _ ht) v]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dir,
    sameAngle_add_iff]

theorem gen_chart {t : ℝ} (ht : t ∈ I) (u : ℝ × ℝ) :
    gen B s X M N ε (X t u) = fderiv ℝ (X t) u (dir M N ε t) := by
  rw [chart_fderiv_val h.frame (h.chart ht)]
  simp only [gen, profA, profa, (h.chart_mem' ht u).2]

theorem act_velocity {x : E3} (hx : x ∈ V) (v : ℝ) :
    HasDerivAt (fun w => act V s X M N ε U w x)
      (gen B s X M N ε (act V s X M N ε U v x)) v := by
  have ht := h.mem_I hx
  have he : (fun w => act V s X M N ε U w x) =
      fun w => X (s x) (U x + w • dir M N ε (s x)) := funext fun w => act_of_mem hx w
  rw [he, act_of_mem hx, h.gen_chart ht]
  have hl : HasDerivAt (fun w : ℝ => U x + w • dir M N ε (s x)) (dir M N ε (s x)) v := by
    simpa using ((hasDerivAt_id v).smul_const (dir M N ε (s x))).const_add (U x)
  exact ((chart_differentiable (h.chart ht)) _).hasFDerivAt.comp_hasDerivAt v hl

/-- **The angular description in every primitive representation.** -/
theorem orbit {t : ℝ} (ht : t ∈ I) (Y : ℝ × ℝ → E3) (M' N' : ℤ) (b' : ℝ → ℝ)
    (hY : IsPrimitiveRepresentation (leaf V s t) B s Y M' N' b') :
    ∃ ε' : ℝ, (ε' = 1 ∨ ε' = -1) ∧
      HasAngularOrbit (act V s X M N ε U) (gen B s X M N ε) Y M' N' ε' := by
  obtain ⟨b, hb⟩ := h.rep t ht
  obtain ⟨ε', hε', hK, hΦ⟩ := angular_description_transfer h.frame (h.band.label.compact t ht)
    hb hY (h.sign t ht) (fun u => h.gen_chart ht u) (fun u v => h.act_chart ht u v)
  exact ⟨ε', hε', fun u => ⟨hK u, fun v => hΦ u v⟩⟩

theorem strength_act {x : E3} (hx : x ∈ V) (v : ℝ) :
    strengthSq B (act V s X M N ε U v x) = strengthSq B x := by
  obtain ⟨b, hb⟩ := h.rep (s x) (h.mem_I hx)
  rw [act_of_mem hx]
  conv_rhs => rw [← h.base x hx]
  simp only [strengthSq]
  have e : v • dir M N ε (s x) = (v * ε (s x)) • ((N (s x) : ℝ), (M (s x) : ℝ)) := by
    simp only [dir, smul_smul]
  rw [e, strength_add_actionVector hb.2]

theorem prof_ne {t : ℝ} (ht : t ∈ I) :
    profA B X M N ε t ≠ 0 ∨ profa B s X M N ε t ≠ 0 := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  apply h.dir_ne_zero ht
  apply (h.chart ht).immersion 0
  rw [map_zero, chart_fderiv_val h.frame (h.chart ht)]
  simp only [profA, profa] at hcon
  rw [hcon.1, hcon.2, frameField_zero]

theorem gen_ne_zero {x : E3} (hx : x ∈ V) : gen B s X M N ε x ≠ 0 :=
  frameField_ne_zero (h.frame.nonzero x hx) (h.frame.tangent x hx) (h.frame.regular x hx)
    (h.prof_ne (h.mem_I hx))

theorem gen_contDiffOn : ContDiffOn ℝ ∞ (gen B s X M N ε) V := by
  intro x hx
  have hsx := h.frame.contDiffAt_label hx
  have hIx : I ∈ nhds (s x) := h.band.label.interval_open.mem_nhds (h.mem_I hx)
  exact (contDiffAt_frameField_fun (h.frame.contDiffAt_field hx) hsx (h.frame.nonzero x hx)
    ((h.pairing_smooth'.contDiffAt hIx).comp x hsx)
    ((h.speed_smooth'.contDiffAt hIx).comp x hsx)).contDiffWithinAt

/-- **Orientation.** One sign serves a whole smooth family with a fixed primitive pair. -/
theorem orientation (D : Set ℝ) (hD : IsBandInterval I D) (Y : ℝ → ℝ × ℝ → E3)
    (hY : IsJointFamily V B s D Y) (M' N' : ℤ) (hph : HasFamilyPhase B D Y M' N') :
    ∃ ε' : ℝ, (ε' = 1 ∨ ε' = -1) ∧
      ∀ t ∈ D, HasAngularOrbit (act V s X M N ε U) (gen B s X M N ε) (Y t) M' N' ε' := by
  obtain ⟨hDI, hDo, hDc, ⟨t₀, ht₀⟩⟩ := hD
  have hrep : ∀ t ∈ D, ∃ ε' : ℝ, (ε' = 1 ∨ ε' = -1) ∧
      HasAngularOrbit (act V s X M N ε U) (gen B s X M N ε) (Y t) M' N' ε' := by
    intro t ht
    obtain ⟨b, hb⟩ := hph t ht
    exact h.orbit (hDI ht) (Y t) M' N' b ⟨hY.chart t ht, hb⟩
  have hk : ((N' : ℝ), (M' : ℝ)) ≠ 0 := by
    obtain ⟨b, hb⟩ := hph t₀ ht₀
    exact pair_ne_zero hb.1
  obtain ⟨ε', hε', hK⟩ := sign_const_of_family hDo hDc.isPreconnected hY
    h.gen_contDiffOn.continuousOn hk
    (fun t ht => by
      obtain ⟨e, he, hO⟩ := hrep t ht
      exact ⟨e, he, fun u => (hO u).1⟩) ht₀
  refine ⟨ε', hε', fun t ht => ?_⟩
  obtain ⟨e, he, hO⟩ := hrep t ht
  have hee : e = ε' := by
    have h1 := ((hO 0).1).symm.trans (hK t ht 0)
    have h2 := (hY.chart t ht).immersion 0 h1
    have h3 : (e - ε') • ((N' : ℝ), (M' : ℝ)) = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 hk
  rw [← hee]
  exact hO

end

end Setting

end QS.RegularAction
