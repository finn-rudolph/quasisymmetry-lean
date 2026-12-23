module

public import QS.Proofs.CoreBinormalHarmonic
public import QS.Proofs.CoreBinormalContractions
import QS.Proofs.CoreVariationSeventh
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationSixth
import QS.Proofs.CoreVariationLaplace
import QS.Lib.Vector3

/-! Vanishing of the scalar jet with coefficients fixed in every degree at least four. -/

public section
namespace QS.CoreBinormal
open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x n e o : E3} {W Γ : Set E3} {B K : E3 → E3} {p Ψ f : E3 → ℝ}
    {d : ℕ} {P : Scan x} {r c : ℝ}

theorem Scan.Jet.kill_scalar (h : P.Jet W (d+4) f) (hp : Plane n e (B x))
    (hB : ContDiffOn ℝ ∞ B W)
    (hn : inner ℝ n (fderiv ℝ B x n) = 0) (he : fderiv ℝ B x e = 0)
    (hs : inner ℝ e (fderiv ℝ B x n) ≠ 0)
    (hb : ∀ l : List E3, l.length = d+3 → P.Reads (ds l (dirB B f)) 0)
    (ht : ∀ l : List E3, l.length = d+2 → P.Reads (ds l (lap f)) 0)
    (hm : ∀ l : List E3, l.length = d+1 → P.sym (strainHess B f) (n :: l) = 0)
    (l : List E3) (hl : l.length = d+4) : P.sym f l = 0 := by
  have hb' (k : List E3) (hk : k.length + 1 = d+4) : P.sym f (B x :: k) = 0 :=
    (h.dir hB (by omega : k.length = d+3)).unique (hb k (by omega))
  apply h.harmonic_zero hp hb' _ _ (by omega) l hl
  · intro k hk
    exact (h.lap_read hp (by omega : k.length = d+2) (fun w => hb' _ (by simp; omega))).unique
      (ht k (by omega))
  · intro k hk
    have ha := h.strain_read hp hB (by simp; omega : (n :: k).length = d+2)
      (fun w => hb' _ (by simp; omega))
    rw [hm k (by omega), he,
      h.resolve hp (by simp; omega : (n :: n :: k).length + 1 = d+4)
        (hb' _ (by simp; omega)) (fderiv ℝ B x n),
      h.expand (0 : E3) (by simp; omega), hn] at ha
    simp only [PiLp.zero_apply, zero_mul, zero_add, Finset.sum_const_zero, add_zero] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left hs

theorem lap_order (hS : Setting W B K p) (o e : E3) :
    IsLinOrder W 1 (varU B K o e) (varV B o e) (lap (varu B K p o e)) := by
  refine ((hS.strainTrace_order o e).const_mul (-2)).congr fun y hy => ?_
  linarith [hS.row4 o e hy]

theorem shear_order (hS : Setting W B K p) (o e : E3) :
    IsLinOrder W 2 (varU B K o e) (varV B o e)
      (dirB (gradient (totalPressure B p)) (strainHess B (varu B K p o e))) := by
  refine ((hS.row7 o e).const_mul (1/4)).congr fun y _ => ?_
  simp only [dirB, comp, gradient_apply, pd]
  ring

/-- Lower-order jets vanish and the current homogeneous part of u is bounded.
The common symbol kernel makes that part vanish too. -/
theorem scalar_vanish (hS : Setting W B K p) (hxW : x ∈ W) (hΓ : IsAxisCircle Γ o e r)
    (hx : x ∈ Γ) (fr : IsKernelFrame B K p Ψ o e r c x) (hc : 0 < c)
    (hn : P.Reads (jetNorm (d+3) (varU B K o e) (varV B o e)) 0)
    (hb : ∀ k : List (Fin 3), k.length = d+4 → P.Bounded (pds k (varu B K p o e)))
    (l : List E3) (hl : l.length = d+4) : P.sym (varu B K p o e) l = 0 := by
  have X := hS.varU_smooth o e
  have Y := hS.varV_smooth o e
  have h : P.Jet W (d+4) (varu B K p o e) :=
    ⟨hxW, hS.isOpen, hS.varu_smooth o e, fun k hk =>
      Scan.order_ds_zero hxW hS.isOpen X Y (hS.varu_order o e) hn (by omega),
      fun k hk => Scan.bounded_ds hxW hS.isOpen (hS.varu_smooth o e) k
        fun j hj => hb j (hj.trans hk)⟩
  obtain ⟨hN, hshear, hg⟩ := fr.normal hΓ.2.1
  apply h.kill_scalar (fr.plane hc hΓ hx) hS.field_smooth hN fr.strain_binormal hshear _ _ _ l hl
  · intro k hk
    rw [Setting.dirB_varu]
    exact Scan.order_ds_zero hxW hS.isOpen X Y (hS.vard_order o e) hn (by omega)
  · intro k hk
    exact Scan.order_ds_zero hxW hS.isOpen X Y (lap_order hS o e) hn (by omega)
  · intro k hk
    have hs := h.strain_jet hS.field_smooth
    have ha := (hs.dir hS.c_smooth hk).unique
      (Scan.order_ds_zero hxW hS.isOpen X Y (shear_order hS o e) hn (by omega))
    rw [hg, hs.expand _ (by omega)] at ha
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at ha
    rw [hs.expand _ (by omega)]
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (pow_ne_zero 2 hc.ne'))).resolve_left hΓ.2.1.ne'

end QS.CoreBinormal
