module

public import QS.Proofs.CoreFormalPeriodic

/-! The cylindrical equations, written with scalar projections instead of
contravariant components. Let W = K - R. With g = |X|² = |D|², write
g W = u X + v D + g z Y and g B = p X + t D + q Y. Thus no division by
the cylindrical radius is used. Substitution of the cross product in the strain identity
gives the three strain rows below. H denotes an angular primitive of h,
and A is an invariant function with vertical derivative one on the core. -/

@[expose] public section
noncomputable section
namespace QS.CoreFormal.Tube

variable {F : Tube} {m k : ℕ} {f g : F.S}

theorem Ord.cancel (h : F.Ord m (f*g)) (hf : ∀ x ∈ F.Γ, F.ev x f ≠ 0) : F.Ord m g := by
  induction m with
  | zero => exact ord_zero _
  | succ m ih =>
    have hg := ih (h.mono (by omega))
    apply hg.up
    intro i j hij x hx
    have he := h i j (by omega) x hx
    rw [hg.lead _ hij.le hx] at he
    exact (mul_eq_zero.mp he).resolve_left (hf x hx)

theorem Ord.solve {w : F.S} (hr : F.LocalZero w) (hs : F.Ord m g)
    (he : w = f + g) : F.Ord m f := by
  have h := (hr.ord m).sub hs
  rwa [he, add_sub_cancel_right] at h

theorem Ord.exact {w : F.S} (h : F.Ord m (f - F.D w)) (i j : ℕ) (hij : i+j < m) :
    F.Exact (F.J i j f) := by
  refine ⟨F.J i j w, fun x hx => ?_⟩
  have e := h i j hij x hx
  rwa [map_sub, F.JD, map_sub, sub_eq_zero] at e

structure Rows (F : Tube) where
  u : F.S
  v : F.S
  z : F.S
  p : F.S
  t : F.S
  q : F.S
  g : F.S
  h : F.S
  H : F.S
  A : F.S
  τ : ℝ
  ρ : ℝ
  τ_ne : τ ≠ 0
  ρ_ne : ρ ≠ 0
  tv : ∀ x ∈ F.Γ, F.ev x t = τ
  gv : ∀ x ∈ F.Γ, F.ev x g = ρ
  ya : ∀ x ∈ F.Γ, F.ev x (F.Y A) = 1
  u0 : F.Ord 1 u
  v0 : F.Ord 1 v
  z0 : F.Ord 1 z
  p0 : F.Ord 1 p
  q0 : F.Ord 1 q
  h0 : F.Ord 1 h
  trace : ∀ x ∈ F.Γ, F.ev x (F.Y q) = -F.ev x (F.X p)
  div : F.LocalZero (F.X u + F.D v + g * F.Y z)
  radial : F.LocalZero
    (t * (F.X v - v - v + F.D u) + p * (F.X u - u) + p * (F.X u - u) +
      q * (F.X z + F.Y u) + (t*g*z - g*q - q*v)*h)
  vertical : F.LocalZero
    (t * (F.Y v + F.D z) + p * (F.X z + F.Y u) + q * F.Y z + q * F.Y z +
      (g*p + p*v - t*u)*h)
  angular : F.LocalZero
    (t * (F.D v + u) + t * (F.D v + u) + p * (F.X v - v - v + F.D u) +
      q * (F.Y v + F.D z) + (q*u - g*p*z)*h)
  transport : F.LocalZero (t * F.D h + p * F.X h + q * F.Y h)
  commute : F.LocalZero
    (g * F.D p + u * F.X p + v * F.D p + g*z * F.Y p -
      (p * F.X u + t * F.D u + q * F.Y u))
  potential : F.LocalZero (g * (h - F.D H) - (u * F.X H + v * F.D H + g*z * F.Y H))
  invariant : F.LocalZero (g * F.D A + u * F.X A + v * F.D A + g*z * F.Y A)

namespace Rows
variable (R : F.Rows)

theorem tn : ∀ x ∈ F.Γ, F.ev x R.t ≠ 0 := fun x hx => (R.tv x hx).symm ▸ R.τ_ne
theorem gn : ∀ x ∈ F.Γ, F.ev x R.g ≠ 0 := fun x hx => (R.gv x hx).symm ▸ R.ρ_ne

/-- The inductive hypotheses. d is one less than the order of W. -/
structure At (d : ℕ) : Prop where
  u : F.Ord (d+1) R.u
  v : F.Ord (d+1) R.v
  z : F.Ord (d+1) R.z
  h : F.Ord d R.h

/-- The first reduction of the strain rows and divergence: at degree d+1
only the pure radial derivative of the vertical component can remain. -/
structure Shape (d : ℕ) : Prop extends R.At d where
  u' : F.Ord (d+2) R.u
  v' : F.Ord (d+2) R.v
  yz : F.Ord (d+1) (F.Y R.z)

variable {R} {d : ℕ}

theorem At.xv (s : R.At d) : F.Ord (d+1) (F.X R.v) := by
  apply Ord.cancel _ R.tn
  have ha := (s.u.X (k := d) le_rfl).sub (s.u.mono (by omega))
  have hb := (s.z.X (k := d) le_rfl).add (s.u.Y le_rfl)
  have hc := ((R.z0.mul_left (R.t*R.g)).sub (R.q0.mul_left R.g)).sub (R.q0.mul_right R.v)
  have hp := R.p0.mul ha (n := d+1) (by omega)
  exact Ord.solve R.radial ((((((s.u.D.sub s.v).sub s.v).mul_left R.t).add hp).add hp).add
    (R.q0.mul hb (by omega)) |>.add (hc.mul s.h (by omega))) (by ring)

theorem At.yv (s : R.At d) : F.Ord (d+1) (F.Y R.v) := by
  apply Ord.cancel _ R.tn
  have hb := (s.z.X (k := d) le_rfl).add (s.u.Y le_rfl)
  have hc := ((R.p0.mul_left R.g).add (R.p0.mul_right R.v)).sub (R.u0.mul_left R.t)
  have hq := R.q0.mul (s.z.Y (k := d) le_rfl) (n := d+1) (by omega)
  exact Ord.solve R.vertical (((((s.z.D.mul_left R.t).add (R.p0.mul hb (by omega))).add
    hq).add hq).add (hc.mul s.h (by omega))) (by ring)

theorem At.v_up (s : R.At d) : F.Ord (d+2) R.v := by
  apply s.v.up
  intro i j hij x hx
  cases i with
  | succ i => rw [← F.JX]; exact s.xv _ _ (by omega) x hx
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [← F.JY]
    exact s.yv _ _ (by omega) x hx

theorem At.u_up (s : R.At d) : F.Ord (d+2) R.u := by
  have ha := ((s.xv.sub s.v).sub s.v).add s.u.D
  have hb := s.yv.add s.z.D
  have hc := (R.q0.mul s.u (n := d+2) (by omega)).sub ((R.p0.mul_left R.g).mul s.z (by omega))
  have hv := s.v_up.D.mul_left R.t
  have h : F.Ord (d+2) ((R.t + R.t)*R.u) :=
    Ord.solve R.angular ((((hv.add hv).add (R.p0.mul ha (by omega))).add
      (R.q0.mul hb (by omega))).add (hc.mul_right R.h)) (by ring)
  exact h.cancel fun x hx => by rw [map_add, ← two_mul]; exact mul_ne_zero two_ne_zero (R.tn x hx)

theorem At.shape (s : R.At d) : R.Shape d := by
  refine ⟨s, s.u_up, s.v_up, Ord.cancel ?_ R.gn⟩
  exact Ord.solve R.div ((s.u_up.X (k := d+1) le_rfl).add s.v.D) (by ring)

theorem At.h_exact (s : R.At d) (i j : ℕ) (hij : i+j = d) : F.Exact (F.J i j R.h) := by
  have hu := s.u.mul_right (F.X R.H)
  have hv := s.v.mul_right (F.D R.H)
  have hz := (s.z.mul_left R.g).mul_right (F.Y R.H)
  have h := (R.potential.ord (d+1)).add ((hu.add hv).add hz)
  rw [sub_add_cancel] at h
  exact (h.cancel R.gn).exact i j (by omega)

theorem Shape.z_exact (s : R.Shape d) : F.Exact (F.J (d+1) 0 R.z) := by
  have ha : F.Ord 1 (F.Y R.A - 1) :=
    ord_one fun x hx => by rw [map_sub, map_one, R.ya x hx, sub_self]
  have hu := s.u'.mul_right (F.X R.A)
  have hv := s.v'.mul_right (F.D R.A)
  have hz := (s.z.mul_left R.g).mul ha (n := d+2) (by omega)
  have h : F.Ord (d+2) (R.g * (R.z - F.D (-R.A))) :=
    Ord.solve R.invariant ((hu.add hv).add hz) (by rw [map_neg]; ring)
  exact (h.cancel R.gn).exact _ _ (by omega)

theorem At.dp (s : R.At d) : F.Ord (d+1) (F.D R.p) := by
  have hu := s.u.mul_right (F.X R.p)
  have hv := s.v.mul_right (F.D R.p)
  have hz := (s.z.mul_left R.g).mul_right (F.Y R.p)
  have hx := R.p0.mul (s.u.X (k := d) le_rfl) (n := d+1) (by omega)
  have hy := R.q0.mul (s.u.Y (k := d) le_rfl) (n := d+1) (by omega)
  exact (Ord.solve R.commute (((hu.add hv).add hz).sub
    ((hx.add (s.u.D.mul_left R.t)).add hy)) (f := R.g * F.D R.p) (by ring)).cancel R.gn

end Rows
end QS.CoreFormal.Tube
