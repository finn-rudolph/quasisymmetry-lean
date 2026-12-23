module

public import QS.Proofs.CoreExampleAxisym
public import QS.Proofs.CoreExampleSolid

/-! A rank-one control of `PrimitiveRanks` (`statements/PrimitiveRanks.md`, Witnesses) from its
geometry.

`RankOneGeometry Ψ W b` collects the topological and chart data of the solid `W` around `Γ`: a
rotation-invariant open solid torus in `q > 0` on which `Ψ` labels `(0, b)` regularly with
compact connected levels, the enclosure and shrinking conditions of `AngularRigidity`, and on
each level one primitive representation in which the rotation is the longitude translation.

`hasRankOneFilling_of`: for an axisymmetric primitive `Axi.psi` satisfying Grad–Shafranov, with
`Ψ = Ψ_t = 0` on `Γ`, the geometry and the axial Hessian give `HasRankOneFilling`. All field
identities, the equilibrium, the extended action and the core data are proved here. -/

@[expose] public section

namespace QS.CoreExample

open Real FillingExample RotationExample
open scoped ContDiff

/-- The geometric data of a rank-one control on a solid `W` with label interval `(0, b)`. -/
structure RankOneGeometry (Ψ : E3 → ℝ) (W : Set E3) (b : ℝ) : Prop where
  pos : 0 < b
  q_pos : ∀ x ∈ W, 0 < q x
  solid : IsOpenSolidTorus W
  isOpen : IsOpen W
  rot_mem : ∀ v : ℝ, ∀ x ∈ W, rotatePoint 0 north v x ∈ W
  axis : Γ ⊆ W
  image_eq : Ψ '' (W \ Γ) = Set.Ioo 0 b
  regular : ∀ x ∈ W \ Γ, gradient Ψ x ≠ 0
  compact : ∀ t ∈ Set.Ioo 0 b, IsCompact (leaf (W \ Γ) Ψ t)
  connected : ∀ t ∈ Set.Ioo 0 b, IsConnected (leaf (W \ Γ) Ψ t)
  enclosed : ∀ t ∈ Set.Ioo 0 b, IsCompact (inside W Γ Ψ t) ∧ Γ ⊆ interior (inside W Γ Ψ t)
  shrinking : ∀ W' : Set E3, IsOpen W' → Γ ⊆ W' → ∃ t ∈ Set.Ioo 0 b, inside W Γ Ψ t ⊆ W'
  chart : ∀ t ∈ Set.Ioo 0 b, ∃ (X : ℝ × ℝ → E3) (c : ℝ → ℝ),
    IsPrimitiveRepresentation (leaf (W \ Γ) Ψ t) (rankOneField Ψ) Ψ X 1 0 c ∧
    HasAngularOrbit (rotatePoint 0 north) (cross north) X 1 0 1

namespace Axi

variable {A : Axi} {W : Set E3} {b : ℝ}

theorem gradient_pressure (hA : A.Good) (p₀ : ℝ) {x : E3} (hx : 0 < q x) :
    gradient (fun y => p₀ - A.psi y) x = -!₂[2 * x 0 * A.P x, 2 * x 1 * A.P x, A.Z x] := by
  rw [gradient_of_lin3 (d3_sub (hasFDerivAt_lin3_const p₀ x) (hasFDerivAt_psi hA hx))]
  apply ext3 <;> simp

theorem isEquilibrium_rankOne (hA : A.Good) (hG : A.GS) (hW : IsOpen W)
    (hq : ∀ x ∈ W, 0 < q x) (p₀ : ℝ) :
    IsEquilibrium W (rankOneField A.psi) (fun y => p₀ - A.psi y) where
  isOpen := hW
  field_smooth := ((contDiffOn_field hA).mono hq).congr fun x hx => rankOneField_eq hA (hq x hx)
  pressure_smooth := contDiffOn_const.sub ((contDiffOn_psi hA).mono hq)
  nonzero := fun x hx => by
    rw [rankOneField_eq hA (hq x hx)]
    exact field_ne_zero (hq x hx).ne'
  solenoidal := fun x hx => by
    rw [divergence_congr (rankOneField_eventually hA (hq x hx)), divergence_field hA (hq x hx)]
  balance := fun x hx => by
    rw [curl_congr (rankOneField_eventually hA (hq x hx)), rankOneField_eq hA (hq x hx),
      balance_field hA hG (hq x hx), gradient_pressure hA p₀ (hq x hx)]

theorem hasRankOneFilling_of (hA : A.Good) (hG : A.GS) (hc0 : A.c0 1 = 0) (hd0 : A.d0 1 = 0)
    (hgeo : RankOneGeometry A.psi W b) (n : E3 → E3)
    (hn : ∀ x ∈ Γ, primitiveRank A.psi x = 1 ∧
      ∀ v : E3, primitiveHessian A.psi x v = inner ℝ v (n x) • n x) (p₀ : ℝ) :
    HasRankOneFilling A.psi n p₀ := by
  have hq := hgeo.q_pos
  have hΓ := hgeo.axis
  have hW := hgeo.isOpen
  have hV : IsOpen (W \ Γ) := hW.sdiff isClosed_Γ
  have heq := isEquilibrium_rankOne hA hG hW hq p₀
  have hgradΓ : ∀ x ∈ Γ, fderiv ℝ A.psi x = 0 := fun x hx =>
    fderiv_eq_zero_of_gradient (gradient_psi_on_Γ hA hd0 hx)
  have hBΓ : ∀ x ∈ Γ, rankOneField A.psi x = cross north x := fun x hx => by
    rw [rankOneField_eq hA (hq x (hΓ hx)), field_on_Γ hd0 hx]
  have hrot : ∀ x ∈ W, ∀ v : ℝ, rankOneField A.psi (rotatePoint 0 north v x) =
      rotateVector north v (rankOneField A.psi x) := fun x hx v => by
    rw [rankOneField_eq hA (hq _ (hgeo.rot_mem v x hx)), rankOneField_eq hA (hq x hx),
      field_rot]
  have hlabel : IsRegularLabel (W \ Γ) (rankOneField A.psi) (fun y => p₀ - A.psi y) A.psi
      (Set.Ioo 0 b) :=
    { isOpen := hV
      interval_open := isOpen_Ioo
      interval_connected := Set.ordConnected_Ioo
      interval_nonempty := ⟨b / 2, by linarith [hgeo.pos], by linarith [hgeo.pos]⟩
      image_eq := hgeo.image_eq
      smooth := (contDiffOn_psi hA).mono fun x hx => hq x hx.1
      regular := hgeo.regular
      tangent := fun x hx => by
        rw [rankOneField_eq hA (hq x hx.1), gradient_psi hA (hq x hx.1)]
        exact tangent_field (hq x hx.1).ne'
      compact := hgeo.compact
      connected := hgeo.connected
      pressure := fun t _ x hx y hy => by
        show p₀ - A.psi x = p₀ - A.psi y
        rw [hx.2, hy.2] }
  have hprim : IsActionPrimitive W (rankOneField A.psi) (cross north) A.psi :=
    { smooth := (contDiffOn_psi hA).mono hq
      gradient_eq := fun x hx => by
        rw [rankOneField_eq hA (hq x hx), cross_field_K (hq x hx).ne', gradient_psi hA (hq x hx)] }
  have hreg : IsRegularAngularAction (W \ Γ) (rankOneField A.psi) A.psi (Set.Ioo 0 b)
      (rotatePoint 0 north) (cross north) A.psi (fun _ => 1) (fun _ => 1) :=
    isRegularAngularAction_rot (p := fun y => p₀ - A.psi y)
      ⟨isEquilibrium_mono heq hV Set.sdiff_subset, hlabel⟩
      (fun v x hx => ⟨hgeo.rot_mem v x hx.1, fun h => hx.2 ((mem_Γ_rot_iff v x).1 h)⟩)
      (fun x hx => (hq x hx.1).ne') (fun x hx v => hrot x hx.1 v)
      (fun x _ v => psi_rot v x)
      (fun t ht => by
        obtain ⟨X, c, hX, hO⟩ := hgeo.chart t ht
        exact ⟨X, 1, 0, c, 1, hX, Or.inl rfl, hO⟩)
      contDiffOn_const contDiffOn_const (fun _ _ => Or.inl one_ne_zero)
      (actionPrimitive_mono hprim Set.sdiff_subset)
      ⟨id, contDiffOn_id, fun t _ => hasDerivAt_id t, fun _ _ => rfl⟩
      (fun x hx => by
        simp only [angularPairing]
        rw [rankOneField_eq hA (hq x hx.1)]
        exact pairing_field (hq x hx.1).ne')
      (fun x _ => (one_smul ℝ _).symm)
      (fun x hx => by
        simp only [strengthSq]
        rw [rankOneField_eq hA (hq x hx.1), gradient_psi hA (hq x hx.1)]
        exact decomposition_field (hq x hx.1).ne')
  have hext : IsExtendedAngularAction W Γ (rankOneField A.psi) A.psi (Set.Ioo 0 b)
      (rotatePoint 0 north) (cross north) A.psi (fun _ => 1) (fun _ => 1) :=
    { regular := hreg
      action := isFreeCircleAction_rot (fun v x hx => hgeo.rot_mem v x hx)
        (fun x hx => (hq x hx).ne')
      primitive := hprim }
  refine ⟨W, b, hgeo.pos, hq, ?_, ?_, fun x hx => gradient_ne_zero_of_fderiv (hgeo.regular x hx),
    hn⟩
  · exact {
      solid := hgeo.solid
      equilibrium := heq
      axis := isMagneticAxis_W hΓ hBΓ
      label := hlabel
      enclosed := hgeo.enclosed
      shrinking := hgeo.shrinking
      angular := fun t ht => by
        obtain ⟨X, c, hX, -⟩ := hgeo.chart t ht
        exact ⟨X, 1, 0, c, hX⟩ }
  · refine hasCoreData_rot_W hΓ hext heq hrot hBΓ p₀ (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => psi_on_Γ hc0 hx) hgradΓ
    · show p₀ - A.psi x = p₀
      rw [psi_on_Γ hc0 hx, sub_zero]
    · rw [show (fun y => p₀ - A.psi y) = fun y => p₀ - A.psi y from rfl, fderiv_const_sub,
        hgradΓ x hx, neg_zero]

end Axi

end QS.CoreExample
