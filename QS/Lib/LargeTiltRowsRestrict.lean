module

public import QS.Lib.LargeTiltRowsLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The pressure equation solves for w with the constant coefficient
−12, even when its profile multiplier vanishes. The two polar rows
then ensure the scaled derivative restricts to the coordinate algebra. -/

@[expose] public section

namespace QS.LargeTilt.Rows

noncomputable section

section

variable {A : Type} [CommRing A] [Algebra ℂ A] (k : Constants) (p : Frame A)

theorem Constants.rate_off (w : A) : k.rate p - 1 ∈ p.off w := by
  have hc : p.c ∈ p.normal w := Ideal.subset_span (by simp)
  have hv : p.v ∈ p.normal w := Ideal.subset_span (by simp)
  have hh : k.rate p - 1 = p.c*(2*algebraMap ℂ A k.n*p.v*p.l+
      p.c*(algebraMap ℂ A k.shift-(algebraMap ℂ A k.n*p.l)^2)) := by
    unfold rate
    ring
  rw [hh]
  exact Submodule.mem_sup_left (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (add_mem (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hv)) (Ideal.mul_mem_right _ _ hc)))

private theorem t_cut : k.t p ∈ p.cut :=
  Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (l_cut p))
private theorem tilt_cut : k.tilt p ∈ p.cut :=
  Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (c_cut p))

theorem Constants.errA_cut : k.errA p ∈ p.cut :=
  add_mem (Ideal.mul_mem_left _ _ (t_cut k p)) (Ideal.mul_mem_left _ _ (tilt_cut k p))

theorem Constants.errM_cut : k.errM p ∈ p.cut :=
  add_mem (add_mem (Ideal.mul_mem_left _ _ (t_cut k p)) (Ideal.mul_mem_left _ _ (tilt_cut k p)))
    (Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_left _ _ (t_cut k p))
      (Ideal.mul_mem_left _ _ (tilt_cut k p))))

/-- The identities live in the coordinate ring once the derivation
has been restricted and the pole recovered. -/
structure Laws (p : Frame A) (D : Derivation ℂ A A) (k : Constants) (w : A) : Prop where
  norm : p.c^2 = p.l*p.y*(p.u^2+p.v^2)
  pole : w = 0 ∨ p.l*w^2 = algebraMap ℂ A (k.pole^2)*p.y^3*(p.u^2+p.v^2) ∧ k.pole ≠ 0
  dc : D p.c = -k.rate p*p.c
  dl : D p.l = 2*(1-p.u)*p.l
  du : D p.u = (p.a-k.rate p)*p.u-p.b*p.v
  dv : D p.v = (p.a-k.rate p)*p.v+p.b*p.u
  db : D p.b = p.s-k.rate p*p.b
  dy : D p.y = 2*(p.u-1-p.a)*p.y
  dw : D w = (4*p.u-4-2*p.a-k.rate p)*w
  da : Good p w false (8*D p.a-p.radial (algebraMap ℂ A k.d)+k.errA p)
  ds : Good p w true (32*D p.s-p.spin (algebraMap ℂ A k.d))
  row : Good p w false (p.pressure (algebraMap ℂ A k.d) (algebraMap ℂ A (k.h16/16)) w+k.errM p)

variable {D : Derivation ℂ A A} {w : A} {p k}

theorem Laws.system (h : Laws p D k w) : System p D k.d (k.h16/16) w := by
  have hr := off_le_cut p w (k.rate_off p w)
  have mul (t : A) : -(k.rate p-1)*t ∈ p.cut := Ideal.mul_mem_right _ _ (neg_mem hr)
  refine ⟨h.norm,h.pole.imp_right (fun a => ⟨k.pole^2,pow_ne_zero _ a.2,a.1⟩),
    ⟨_,h.dc,hr⟩,h.dl,?_,?_,?_,?_,h.ds.cut,h.dy,?_,?_⟩
  · rw [h.du]
    convert mul p.u using 1
    ring
  · rw [h.dv]
    convert mul p.v using 1
    ring
  · simpa only [add_sub_cancel_right] using sub_mem h.da.cut (k.errA_cut p)
  · rw [h.db]
    convert mul p.b using 1
    ring
  · rw [h.dw]
    convert mul w using 1
    ring
  · simpa only [add_sub_cancel_right] using sub_mem h.row.cut (k.errM_cut p)

theorem Laws.zero (h : Laws p D k w) (hd : k.d = 0) : ZeroLaws p D (k.h16/16) w := by
  refine ⟨⟨_,k.rate_off p w,h.dc,h.du,h.dv,h.db,h.dw⟩,?_,k.e,k.f,k.g,?_⟩
  · have hs := h.ds
    rw [hd,map_zero] at hs
    exact hs
  · have ha := h.da.error
    have hm := h.row.error
    simp only [Constants.errA,Constants.errM,hd,map_zero,zero_mul,add_zero,← add_assoc] at ha hm
    exact ⟨ha,hm⟩

end

variable {F : Type} [Field F] [Algebra ℂ F] [CharZero F]

structure Ambient (p : Frame F) (D : Derivation ℂ F F) (k : Constants) (w : F) : Prop where
  norm : p.c^2 = p.l*p.y*(p.u^2+p.v^2)
  pole : w = 0 ∨ p.l*w^2 = algebraMap ℂ F (k.pole^2)*p.y^3*(p.u^2+p.v^2) ∧ k.pole ≠ 0
  dc : D p.c = -k.rate p*p.c
  dl : D p.l = 2*(1-p.u)*p.l
  du : D p.u = (p.a-k.rate p)*p.u-p.b*p.v
  dv : D p.v = (p.a-k.rate p)*p.v+p.b*p.u
  db : D p.b = p.s-k.rate p*p.b
  dy : D p.y = 2*(p.u-1-p.a)*p.y
  dw : D w = (4*p.u-4-2*p.a-k.rate p)*w
  da : Hit p false (8*D p.a-p.radial (algebraMap ℂ F k.d)+k.errA p)
  ds : Hit p true (32*D p.s-p.spin (algebraMap ℂ F k.d))
  row : Hit p false (p.pressure (algebraMap ℂ F k.d) (algebraMap ℂ F (k.h16/16)) w+k.errM p)

private theorem unscale (R : Subalgebra ℂ F) {z : F} (n : ℕ) [n.AtLeastTwo]
    (h : OfNat.ofNat n*z ∈ R) : z ∈ R := by
  have he := mul_mem (R.algebraMap_mem (OfNat.ofNat n : ℂ)⁻¹) h
  rw [map_inv₀,map_ofNat,inv_mul_cancel_left₀ (OfNat.ofNat_ne_zero n)] at he
  exact he

namespace Ambient

variable {p : Frame F} {D : Derivation ℂ F F} {k : Constants} {w : F}
  (h : Ambient p D k w)
include h

theorem pole_mem : w ∈ p.ring := by
  obtain ⟨t,ht,_⟩ := h.row
  have he : p.pressure (algebraMap ℂ F k.d) (algebraMap ℂ F (k.h16/16)) w =
      p.pressure (algebraMap ℂ F k.d) (algebraMap ℂ F (k.h16/16)) 0 - 12*w := by
    simp only [Frame.pressure,mul_zero,sub_zero]
  rw [he] at ht
  apply unscale _ 12
  rw [show 12*w = p.pressure (algebraMap ℂ F k.d) (algebraMap ℂ F (k.h16/16)) 0 +
      k.errM p-t.val by rw [ht]; abel]
  exact (p.self.pressure (algebraMap ℂ p.ring k.d) (algebraMap ℂ p.ring (k.h16/16)) 0 +
    k.errM p.self-t).property

private theorem da_mem : D p.a ∈ p.ring := by
  obtain ⟨t,ht,_⟩ := h.da
  apply unscale _ 8
  rw [show 8*D p.a = t.val+p.radial (algebraMap ℂ F k.d)-k.errA p by rw [ht]; abel]
  exact (t+p.self.radial (algebraMap ℂ p.ring k.d)-k.errA p.self).property

private theorem ds_mem : D p.s ∈ p.ring := by
  obtain ⟨t,ht,_⟩ := h.ds
  apply unscale _ 32
  rw [show 32*D p.s = t.val+p.spin (algebraMap ℂ F k.d) by rw [ht,sub_add_cancel]]
  exact (t+p.self.spin (algebraMap ℂ p.ring k.d)).property

private theorem stable : ∀ z ∈ p.ring, D z ∈ p.ring := by
  intro z hz
  change z ∈ Algebra.adjoin ℂ p.coords at hz
  induction hz using Algebra.adjoin_induction with
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ ha hb h₁ h₂ =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem ha h₂) (mul_mem hb h₁)
  | mem z hz =>
    simp only [Frame.coords,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h.du]
      exact ((p.self.a-k.rate p.self)*p.self.u-p.self.b*p.self.v).property
    · rw [h.dv]
      exact ((p.self.a-k.rate p.self)*p.self.v+p.self.b*p.self.u).property
    · exact h.da_mem
    · rw [h.db]
      exact (p.self.s-k.rate p.self*p.self.b).property
    · exact h.ds_mem
    · rw [h.dy]
      exact (2*(p.self.u-1-p.self.a)*p.self.y).property
    · rw [h.dc]
      exact (-k.rate p.self*p.self.c).property
    · rw [h.dl]
      exact (2*(1-p.self.u)*p.self.l).property

private def deriv : Derivation ℂ p.ring p.ring where
  toFun x := ⟨D x,h.stable x x.property⟩
  map_add' x y := Subtype.ext (map_add D x.val y.val)
  map_smul' c x := Subtype.ext (map_smul D.toLinearMap c x.val)
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' x y := Subtype.ext (D.leibniz x.val y.val)

theorem prepared : Prepared p := by
  let W : p.ring := ⟨w,h.pole_mem⟩
  have g : Laws p.self h.deriv k W := by
    refine ⟨Subtype.ext h.norm,h.pole.imp (fun e => Subtype.ext e)
      (fun a => ⟨Subtype.ext a.1,a.2⟩),Subtype.ext h.dc,Subtype.ext h.dl,Subtype.ext h.du,
      Subtype.ext h.dv,Subtype.ext h.db,Subtype.ext h.dy,Subtype.ext h.dw,?_,?_,?_⟩
    · obtain ⟨a,ha,e⟩ := h.da
      convert e W using 1
      exact Subtype.ext ha.symm
    · obtain ⟨a,ha,e⟩ := h.ds
      convert e W using 1
      exact Subtype.ext ha.symm
    · obtain ⟨a,ha,e⟩ := h.row
      convert e W using 1
      exact Subtype.ext ha.symm
  exact ⟨_,_,_,_,g.system,g.zero⟩

end Ambient
end
end QS.LargeTilt.Rows
