module

public import QS.Proofs.ParticularAlgChart
public import QS.Lib.ParticularAlgReverse
public import QS.Lib.ParticularAlgPrescribed
public import QS.Lib.ParticularAlgFixed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open Pressure TaylorField PressureRowModel Speed
open scoped ContDiff

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

def limit (d : PressureData) (s : ℝ) :=
  ∃ V w, End (relative (taylorAt d.x s - taylorAt d.pD s)) (taylorAt d.k s)
    (taylorAt d.Gc s * (taylorAt d.k s)⁻¹^2) w V

def offset (d : PressureData) (s : ℝ) :=
  taylorAt d.Gc s + (taylorAt d.k s)^2/4

theorem offset_ne (h : Chart d J s) : offset d s ≠ 0 := by
  have hJ := h.regular.isOpen.mem_nhds h.center
  have hg : ContDiffAt ℝ ∞ d.Gc s :=
    (((contDiffOn_pD h.regular).contDiffAt hJ).pow 2).add
      (((contDiffOn_Yc h.regular).contDiffAt hJ).pow 2)
  have hk := h.regular.curvature.contDiffAt hJ
  have he : offset d s = taylorAt (fun t => d.Gc t + d.k t^2*(4:ℝ)⁻¹) s := by
    rw [offset,taylor_add hg ((hk.pow 2).mul contDiffAt_const), taylor_mul (hk.pow 2)
      contDiffAt_const,taylor_pow hk,taylor_const,Complex.ofReal_inv,Complex.ofReal_ofNat,
      map_inv₀,map_ofNat,div_eq_mul_inv]
  rw [he]
  apply taylor_ne_zero
  exact (add_pos_of_pos_of_nonneg (h.positive _ h.center) (by positivity)).ne'

theorem norm_forced (h : Chart d J s)
    (hk : taylorAt d.k s ≠ 0) (hn : taylorAt d.pD s - taylorAt d.x s ≠ 0)
    (hg : taylorAt d.Gc s ∈ alg (taylorAt d.k s)) (ht : limit d s) :
    RealConst (offset d s) := by
  obtain ⟨V,w,he⟩ := ht
  have hn' : taylorAt d.x s - taylorAt d.pD s ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
  have hE : relative (taylorAt d.x s - taylorAt d.pD s) (taylorAt d.k s) =
      -taylorAt d.k s := by
    rw [relative_apply,taylor_k_rate h.regular h.center,div_eq_iff hn']
    ring
  have hc := he.forced hk hE (mul_mem hg (pow_mem (inv_mem (self_mem _)) 2))
  have hd := forced_DG hk hE hc
  rw [relative_apply,div_eq_zero_iff] at hd
  refine ⟨?_,?_⟩
  · rw [Fixed,offset,relative_apply,hd.resolve_right hn',zero_div]
  · rw [offset,map_add,map_div₀,map_pow,map_ofNat,taylor_real,taylor_real]

end

end QS.ParticularAlg.Signed
