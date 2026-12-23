module

public import QS.Proofs.FlatFrontierPrincipalSmooth
public import QS.Proofs.FlatFrontierKernelPivot

/-! Smoothness of the recurrence for the normalized reduced rows. -/

public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierStrip

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    {I : Input} {R : Kernel} (h : Regular R d ε) (hi : Bounded I d ε)

theorem Symbol.up {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {a : Plane × Plane → E} (hs : Symbol ε L square a) :
    Symbol ε L boxP (fun z => a (z.1.2,z.2)) :=
  hs.restrict (p := Prod.snd) (fun _ hz => hz.2) (fun _ _ => contDiffAt_snd)

theorem Symbol.extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {a : Z → E} (hs : Symbol ε L disk a) :
    Symbol ε L boxP (fun z => a (z.1.1,z.2)) :=
  hs.restrict (p := Prod.fst) (fun _ hz => hz.1) (fun _ _ => contDiffAt_fst)

theorem right_symbol {L : ℝ} : Symbol ε L boxP (fun z => (z.1.2.2 : ℂ)) :=
  (Symbol.scalar (c := fun p : Param => p.2.2) fun _ _ => contDiffAt_snd.snd).cplx

include hv hG hk hθ

theorem blend_symbol {g : Y → RowV} (hg : Symbol ε d.L boxP g) (i : ℕ) :
    Symbol ε d.L boxP (blend d θ γ i g) :=
  (lead_symbol hv hG hk hθ i).up.add
    ((param_symbol.extend.mul right_symbol).smul hg)

include hi h

theorem rem_symbol (i : ℕ) : Symbol ε d.L boxP (I.rem R d θ γ i) := by
  induction i with
  | zero => exact hi.base
  | succ i ih =>
    have hb := blend_symbol hv hG hk hθ ih i
    have hc : Symbol ε d.L boxP (pole d θ γ) := (slope_symbols hv hG hk hθ).1.up.neg
    have ht := param_symbol (ε := ε) (L := d.L) |>.extend
    have ha := (h.row hv false i).extend
    rw [Input.rem]
    exact ((hc.smul ih).add
      (ht.smul ((hb.T hv hG.width hG.le_width).add (hb.mixRow hi.N)))).add
        (((ht.pow _).mul (right_symbol.pow _)).smul (ha.mixRow hi.L))

theorem input_valid (hr : d.ModeBoundOn 2 {p | ∃ J r, d.IsSlopeComponent ε k J r ∧
    ∃ i, p = (J, (I.model R d θ γ).res d G i r)}) :
    Valid (I.model R d θ γ) d ε ε G k θ γ :=
  ⟨⟨hG.width,le_rfl⟩,fun i => h.row hv false i.val,
    fun i => lead_symbol hv hG hk hθ i.val,fun i => rem_symbol hv hG hk hθ h hi i.val,
    lead_eq hθ,hr⟩

end QS.FrontierRows
