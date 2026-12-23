module

public import QS.Proofs.DefiniteChartTaylor
public import QS.Proofs.DefiniteChartInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A planar Morse minimum by triangular completion of the square. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk
open scoped ContDiff Topology

noncomputable section

def aa (C : Form) := C (1,0) (1,0)
def ab (C : Form) := (C (1,0) (0,1) + C (0,1) (1,0)) / 2
def bb (C : Form) := C (0,1) (0,1)
def remSq (C : Form) := bb C - (ab C) ^ 2 / aa C

theorem form_eq (C : Form) (z : ℝ × ℝ) :
    C z z = aa C * z.1 ^ 2 + 2 * ab C * z.1 * z.2 + bb C * z.2 ^ 2 := by
  have h : z = z.1 • ((1,0) : ℝ × ℝ) + z.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [h]
  simp only [aa, ab, bb, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem rem_pos {C : Form} (hp : ∀ v, v ≠ 0 → 0 < C v v) :
    0 < aa C ∧ 0 < remSq C := by
  have h : 0 < aa C := hp (1,0) (by simp)
  refine ⟨h, ?_⟩
  have h2 := hp (-(ab C) / aa C, 1) (by simp)
  rw [form_eq] at h2
  convert h2 using 1
  unfold remSq
  dsimp only
  field_simp
  ring

def triangle (C : Form) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (aa C) * (v.1 + ab C / aa C * v.2), Real.sqrt (remSq C) * v.2)

theorem triangle_inj {C : Form} (ha : 0 < aa C) (hb : 0 < remSq C) :
    Function.Injective (triangle C) := by
  intro z w he
  simp only [triangle, Prod.mk.injEq] at he
  have h₂ := mul_left_cancel₀ (Real.sqrt_pos.mpr hb).ne' he.2
  have h₁ := mul_left_cancel₀ (Real.sqrt_pos.mpr ha).ne' he.1
  rw [h₂] at h₁
  exact Prod.ext (add_right_cancel h₁) h₂

theorem triangle_norm {C : Form} (ha : 0 < aa C) (hb : 0 < remSq C) (v : ℝ × ℝ) :
    q (triangle C v) = C v v := by
  simp only [q, triangle, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, form_eq]
  unfold remSq
  field_simp
  ring

theorem triangle_smooth {r : ℝ} {C : ℝ × ℝ → Form} {v : ℝ × ℝ → ℝ × ℝ}
    (hC : ContDiffOn ℝ ∞ C (disc r))
    (hpos : ∀ z ∈ disc r, 0 < aa (C z) ∧ 0 < remSq (C z))
    (hv : ContDiffOn ℝ ∞ v (disc r)) :
    ContDiffOn ℝ ∞ (fun z => triangle (C z) (v z)) (disc r) := by
  have ha : ContDiffOn ℝ ∞ (fun z => aa (C z)) (disc r) :=
    (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hb : ContDiffOn ℝ ∞ (fun z => ab (C z)) (disc r) :=
    (((hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
      ((hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).div_const _
  have he : ContDiffOn ℝ ∞ (fun z => bb (C z)) (disc r) :=
    (hC.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have h₁ : ∀ z ∈ disc r, aa (C z) ≠ 0 := fun _ hz => (hpos _ hz).1.ne'
  have h₂ : ∀ z ∈ disc r, remSq (C z) ≠ 0 := fun _ hz => (hpos _ hz).2.ne'
  have hd : ContDiffOn ℝ ∞ (fun z => remSq (C z)) (disc r) :=
    he.sub ((hb.pow 2).div ha h₁)
  exact ((ha.sqrt h₁).mul (hv.fst.add ((hb.div ha h₁).mul hv.snd))).prodMk
    ((hd.sqrt h₂).mul hv.snd)

/-- The inverse Morse map is defined on a disk around zero, with injective
differential at every point. Its squared radius equals the given function. -/
theorem morse {r : ℝ} {f : ℝ × ℝ → ℝ} (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (disc r))
    (hz : f 0 = 0) (hd : fderiv ℝ f 0 = 0)
    (hp : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) 0 v v) :
    ∃ (δ : ℝ) (G : ℝ × ℝ → ℝ × ℝ), 0 < δ ∧ G 0 = 0 ∧ ContDiffOn ℝ ∞ G (disc δ) ∧
      MapsTo G (disc δ) (disc r) ∧ InjOn G (disc δ) ∧
      (∀ z ∈ disc δ, Function.Bijective (fderiv ℝ G z)) ∧
      ∀ z ∈ disc δ, f (G z) = q z := by
  obtain ⟨C, hs, he, hpos⟩ := quadratic_form hr hf hz hd hp
  obtain ⟨ha,hb⟩ := rem_pos hpos
  have hc := hs.continuousOn.continuousAt ((open_disc _).mem_nhds (zero_disc hr))
  have h₁ : ContinuousAt (fun z => aa (C z)) 0 :=
    (hc.clm_apply continuousAt_const).clm_apply continuousAt_const
  have h₂ : ContinuousAt (fun z => remSq (C z)) 0 := by
    have hne := ha.ne'
    unfold remSq bb ab aa at *
    fun_prop
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z ∈ disc r ∧ 0 < aa (C z) ∧ 0 < remSq (C z) :=
    ((open_disc _).eventually_mem (zero_disc hr)).and
      ((h₁.eventually (lt_mem_nhds ha)).and (h₂.eventually (lt_mem_nhds hb)))
  obtain ⟨s, hsp, hsub⟩ := small_disc hev
  let T := fun z => triangle (C z) z
  have hcs : ContDiffOn ℝ ∞ C (disc s) := hs.mono fun _ hx => (hsub _ hx).1
  have hps : ∀ z ∈ disc s, 0 < aa (C z) ∧ 0 < remSq (C z) := fun _ hx => (hsub _ hx).2
  have ht : ContDiffOn ℝ ∞ T (disc s) := triangle_smooth hcs hps contDiffOn_id
  have hm := (open_disc _).mem_nhds (zero_disc hsp)
  have hi : Function.Injective (fderiv ℝ T 0) := by
    apply injective_at_zero (L := fun z => triangle (C z))
      ((ht.contDiffAt hm).differentiableAt (by simp)) _ _ (triangle_inj ha hb)
    · exact fun v => ((triangle_smooth hcs hps (contDiffOn_const (c := v))).contDiffAt
        hm).differentiableAt (by simp)
    · intro t v
      simp only [T, triangle, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.mk.injEq]
      constructor <;> ring
  obtain ⟨δ,G,hδ,hG⟩ := exists_inverse hsp ht (by simp [T, triangle]) hi
  refine ⟨δ, G, hδ, hG.zero, hG.smooth, fun z hx => (hsub _ (hG.maps hx)).1,
    hG.inj, fun _ hx => hG.bij hx, ?_⟩
  intro z hx
  obtain ⟨hy, hA, hB⟩ := hsub _ (hG.maps hx)
  exact (he _ hy).trans ((triangle_norm hA hB (G z)).symm.trans (congrArg q (hG.right z hx)))

end

end QS.DefiniteDisk.Chart
