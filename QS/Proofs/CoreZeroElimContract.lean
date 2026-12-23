module

public import QS.Proofs.CoreZeroElimPressure
import Mathlib.Tactic.Ring
import QS.Lib.Vector3

/-! The triangular solve and the exceptional shear column at degree fifteen. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Contract

/-! The five actual contracted rows from the successive pressure equations. -/

variable (b : Background)

def row15 := Span b (U b 15)
def row16 := Extend b (row15 b) (Vj b 15)
def row16u := Extend b (row16 b) (U b 16)
def row17 := Extend b (row16u b) (Vj b 16)

theorem closed15 : Closed b (row15 b) := (base b).extend _
theorem closed16 : Closed b (row16 b) := (closed15 b).extend _
theorem closed16u : Closed b (row16u b) := (closed16 b).extend _
theorem closed17 : Closed b (row17 b) := (closed16u b).extend _

structure Laws : Prop where
  system : System b
  six : Sixth b
  seven : Seventh b
  block : VanBlock b
  stress : Stress15 b
  zero : Vanishes b (lam b)

variable {b}

theorem Laws.f15 (g : Laws b) : Floor b (row16 b) 15 14 13 := by
  have p := closed16 b
  have u : row16 b (U b 15) := (closed15 b).incl _ ((base b).generator _)
  have f : Floor b (row16 b) 14 15 15 := Floor.low (h := 15) (i := 15) (j := 14) p le_rfl
  have r := g.system.reps p t15 f g.stress (p.mul u ((naturalShear b).up (by decide)))
  exact fun {_} t => r.floor g.system p t15 f u ((closed15 b).generator _) t

theorem Laws.f16 (g : Laws b) : Floor b (row17 b) 16 12 11 := by
  have p := closed17 b
  have u : row17 b (U b 16) := (closed16u b).incl _ ((closed16 b).generator _)
  have f : Floor b (row17 b) 15 14 13 := Floor.map g.f15 fun t => (closed16u b).incl (Vj b 16) ((closed16 b).incl (U b 16) t)
  have r := g.system.reps p t16 f g.stress (p.mul u ((naturalShear b).up (by decide)))
  exact fun {_} t => r.floor g.system p t16 f u ((closed16u b).generator _) t

theorem Laws.e15 (g : Laws b) :
    UnitLink b (Low b) (fixed (lam b)*Vj b 15) (U b 15) :=
  g.six.link g.system (base b) t15 (by decide) (Floor.low (base b) le_rfl) g.stress g.zero

theorem Laws.d15 (g : Laws b) :
    UnitLink b (row15 b) (fixed (lam b)*U b 16) (Vj b 15) :=
  g.seven.link g.block g.system g.stress (closed15 b) t15 t16.left (by decide) (by decide)
    (Floor.low (closed15 b) le_rfl) ((base b).generator _) le_rfl le_rfl

theorem Laws.e16 (g : Laws b) :
    UnitLink b (row16 b) (fixed (lam b)*Vj b 16) (U b 16) :=
  g.six.link g.system (closed16 b) t16 (by decide) g.f15 g.stress g.zero

theorem Laws.d16 (g : Laws b) :
    UnitLink b (row16u b) (fixed (lam b)*U b 17) (Vj b 16) :=
  g.seven.link g.block g.system g.stress (closed16u b) t16 t17.left (by decide) (by decide)
    (Floor.map g.f15 (fun t => (closed16 b).incl _ t)) ((closed16 b).generator _) le_rfl le_rfl

theorem Laws.e17 (g : Laws b) :
    UnitLink b (row17 b) (fixed (lam b)*Vj b 17) (U b 17) :=
  g.six.link g.system (closed17 b) t17 (by decide) g.f16 g.stress g.zero

end Contract

section Triangular

/-! Use unit inverses in the two diagonal solves and perform the three lower substitutions. -/

variable {b : Background} {P : F → Prop} {u v r : F}
theorem Closed.fromSpan (p : Closed b P) (s : P u) (h : Span b u v) : P v :=
  p.use (fun t => p.low t) s h

theorem Laws.first (g : Laws b) :
    First b (lam b) b.amplitude (U b 15) (Vj b 15) (U b 16) := by
  refine ⟨g.e15.reverse (base b),g.d15.reverse (closed15 b),?_⟩
  let χ := fixed (lam b) * b.amplitude
  let P := Extend b (Extend b (Span b χ) (Vj b 15)) (U b 15)
  have m := (base b).extend χ
  have n := m.extend (Vj b 15)
  have p : Closed b P := n.extend _
  have u : P (U b 15) := n.generator _
  have v : P (Vj b 15) := n.incl _ (m.generator _)
  have x : P χ := n.incl _ (m.incl _ ((base b).generator _))
  have y : P (fixed (lam b)*Vj b 16) := p.eq x ((amplitude_eq b).symm.mul _)
  exact p.use (fun t => p.use (fun k => p.fromSpan u k) v t) y
    (g.e16.reverse (closed16 b))

theorem Laws.last (g : Laws b) :
    ∃ a h, Last b (lam b) b.amplitude (U b 15) (Vj b 15) (U b 16)
      (U b 17) (Vj b 17) a h := by
  obtain ⟨a,t,h,m⟩ := g.d16
  obtain ⟨d,f,w,n⟩ := g.e17
  refine ⟨a,d,t,f,h,w,(closed16u b).eq m ((Same.refl _).sub ((amplitude_eq b).mul a)),?_⟩
  let A := Span b b.amplitude
  let B := Extend b A (U b 15)
  let C' := Extend b B (Vj b 15)
  let P := Extend b C' (U b 16)
  have x : Closed b A := (base b).extend _
  have y : Closed b B := x.extend _
  have z : Closed b C' := y.extend _
  have p : Closed b P := z.extend _
  have q : P (U b 16) := z.generator _
  have u : P (U b 15) := z.incl _ (y.incl _ (x.generator _))
  have v : P (Vj b 15) := z.incl _ (y.generator _)
  have c : P b.amplitude := z.incl _ (y.incl _ (x.incl _ ((base b).generator _)))
  have e : P (Vj b 16) := p.eq c (amplitude_eq b).symm
  exact p.use (fun t => p.use (fun k => p.use (fun r => p.fromSpan u r) v k) q t) e n

theorem Laws.links (g : Laws b) :
    ∃ a h d, Links b (lam b) b.amplitude (U b 17) (Vj b 17) a h d := by
  obtain ⟨_,h,j⟩ := g.last
  obtain ⟨a,d,s⟩ := j.solve ((naturalShear b).up (by decide)) g.zero g.first
  exact ⟨a,h,d,s⟩

end Triangular

section Exterior

/-! The three components of the exterior derivative of the actual Π₁₆, including the moving frame. -/

variable {b : Background} {P : F → Prop} {X : VF} {r : F}

theorem exteriorProbe (b : Background) : Probe b 17 1 9 9 10 (sig b 16) := by
  have s := sig_probe (j := 16) (h := 9) (i := 9) b (by decide) (by decide)
    (by decide) (by decide)
  have m := s.exactSize
  exact ⟨⟨s.toFits,by decide,by omega,by omega⟩,s.transverse,by omega⟩

theorem act_pick (b : Background) (X : VF) :
    Same b (act X b.amplitude) (fixed factor * act X (fr (sig b 16) b.projected)) := by
  have t := ((projected_order b).sm (input b)).fr (liveSig b 16)
  apply ((amplitude_eq b).symm.dir X).trans
  apply (act_mul (show Sm b factor from Sm.cnst _) t X).eq
  have k : D X factor = 0 := by
    funext x
    unfold D factor
    simp
  rw [k,show fixed (0:C) = 0 from rfl,zero_mul,add_zero]

theorem exterior (a : Closed b P) (f : Floor b P 16 12 11) (x : Rot b 10 X)
    (s : P (readout (sig b 16) (act X b.projected)-r)) :
    P (act X b.amplitude-r) := by
  let l := sig b 16
  have p := exteriorProbe b
  have m := p.exactSize
  have t : Paid b P 16 0 10 10 b.projected := (f .v).weaken le_rfl (by decide) (by decide)
  have u := t.op_lead a p.toTest (.real x)
  rw [op_basis] at u
  have z := a.scale u (factor_nat b)
  have q : P (readout (basis X::l) b.projected-r) := by
    unfold readout at s ⊢
    apply a.change (a.sub s z)
    unfold l
    ring
  have h := (projected_order b).sm (input b)
  have y : P (readout (l ++ [basis X]) b.projected-r) :=
    a.eq q (((readout_perm h (List.perm_append_singleton _ _)).symm).sub (Same.refl _))
  have v : P (total (swaps (basis X) l) b.projected) := by
    apply a.total
    intro w e
    obtain ⟨g,j⟩ := p.toFits.swaps_mem (.real x) (by decide) w e
    exact t.all ⟨g,by decide,by omega,by omega⟩
  have k := op_fr h (liveSig b 16) (basis X)
  rw [op_basis] at k
  apply a.eq _ (((act_pick b X).trans (k.mul factor)).symm.sub (Same.refl _))
  exact a.change (a.add y (a.mul v (factor_nat b))) (by unfold readout l; ring)

theorem System.partial (g : System b) (f : Floor b (Span b b.amplitude) 16 12 11)
    (u : Rep b (Span b b.amplitude) 17 0 11 11 (phi b) (U b 17))
    (v : Rep b (Span b b.amplitude) 17 0 10 10 b.projected (Vj b 17)) :
    Partial b b.amplitude (U b 17) (Vj b 17) := by
  have a := (base b).extend b.amplitude
  have p := exteriorProbe b
  refine ⟨exterior a f ((rotN b).up (by decide)) ((v.normal a).eval p),
    exterior a f ((rotL b).up (by decide)) ((v.side a).eval p),?_⟩
  rw [← sub_neg_eq_add]
  apply exterior a f ((rotB b).up (by decide))
  have x := ((u.weaken (show 10 ≤ 11 by decide) (show 10 ≤ 11 by decide)).normal a).eval p
  have m := a.read ((g.magV.lower (j := 17) (h := 9) (i := 9) a le_rfl
    (f.weaken le_rfl (by decide) (by decide))).all p.toTest)
  have k := fr_plus (((projected_order b).sm (input b)).dir (smoothB b))
    (((phi_order b).sm (input b)).dir (rotN b).sm) (sig b 16)
  have w := a.eq m (k.mul factor)
  exact a.change (a.sub w x) (by unfold readout; ring)

end Exterior

section Finish

/-! Clear both appearances of the shear after all three components have been recovered. -/

variable {b : Background} {W : Set E3}

theorem Laws.lower (g : Laws b) : Floor b (Span b b.amplitude) 16 12 11 := by
  obtain ⟨u,v,w⟩ := g.first.solve ((naturalShear b).up (by decide)) g.zero
  have p := (base b).extend b.amplitude
  have e : Span b b.amplitude (fixed (lam b)*b.amplitude) :=
    p.mul ((base b).generator _) ((naturalShear b).up (by decide))
  have y := p.fromSpan e w
  have m := p.fromSpan e u
  have n := p.fromSpan e v
  have h := p.eq ((base b).generator b.amplitude) (amplitude_eq b).symm
  intro u₀ h₀
  exact Floor.map g.f16 (fun t => p.use (fun q =>
    p.use (fun r => p.use (fun u => p.fromSpan m u) n r) y q) h t) h₀

theorem Laws.finish (g : Laws b) (hw : b.Ready W) (hs : b.SmallFit W) (tr : Transport b) :
    ∃ V, V ⊆ W ∧ IsOpen V ∧ b.Γ ⊆ V ∧ ∃ w, b.Elimination V w := by
  obtain ⟨_,_,_,s⟩ := g.links
  have a := (base b).extend b.amplitude
  have k := a.back (a.low s.u_row) (a.mul ((base b).generator _) s.u)
  have f : Floor b (Span b b.amplitude) 16 12 11 := fun {_} t => g.lower t
  have r := g.system.reps a t17 f g.stress k
  obtain ⟨γ,eq,m⟩ := (g.system.partial f r.u r.v).gradient
  exact (Geometry.full hw hs).assemble hw tr (amplitude_sm b) s eq m

end Finish

section BaseStress

/-! At degree fifteen, XS vanishes. Tests containing Z already give λU, so trading the first −iY for 2Z−X pays for the test with no spare Z. -/

variable {b : Background} {n : ℕ} {u : F}

theorem Order.xx (s : Row b n u) : Row b (n+1) (xx b u) :=
  s.dir (input b) (rotN b).sm
theorem Order.yy (s : Row b n u) : Row b (n+1) (yy b u) :=
  s.dir (input b) (rotL b).sm

theorem Order.stress (s : Row b n u) : Row b (n+2) (stress b u) :=
  ((((s.xx.xx.mul (nnn b).sm).add (s.yy.xx.mul (nnl b).sm)).add
    (s.xx.yy.mul (nln b).sm))).add (s.yy.yy.mul (nll b).sm)

theorem Order.cancel {a : C} (s : Row b n (fixed a*u)) (p : Sm b a) (e : UnitAt b a) :
    Row b n u := by
  apply (s.mul (p.inv e)).eq
  filter_upwards [e.near p] with x hx z
  exact inv_mul_cancel_left₀ hx _

theorem Order.halve (s : Row b n (twice u)) : Row b n u := by
  apply Order.cancel (a := fun _ => 2) _ (Sm.cnst _) (fun _ _ => two_ne_zero)
  rw [show fixed (fun _ => (2:ℂ)) = (2:F) from rfl,two_mul]
  exact s

theorem Seventh.xs (p : Seventh b) : Row b 2 (xx b (stress b (phi b))) := by
  have v := (((projected_order b).xx.xx).mul (nc b).sm).mul (npivot b).sm
  have h := (Weak.order p).order
  unfold main7 diagV at h
  have g := h.sub (v.add v)
  unfold twice at g
  rw [add_sub_cancel_right] at g
  exact g.halve.halve.cancel (nc b).sm (c_unit b)

theorem System.u15 (g : System b) :
    Rep b (Low b) 15 0 14 15 (phi b) (U b 15) :=
  g.uRep (base b) t15.left (Floor.low (base b) le_rfl)

theorem System.vanishSU (g : System b) (p : Seventh b) :
    Low b (fixed (lam b)*U b 15) := by
  have a := base b
  have e := (g.u15.stress a).normal a
  have q : Paid b (Low b) 15 3 11 12 (xx b (stress b (phi b))) :=
    (Paid.low (j := 14) a p.xs le_rfl).raise
  exact e.zeroValue a q (powers_probe (m := 6) (n := 6) rfl (by decide) (by decide) (by decide))

theorem System.stress15 (g : System b) (p : Seventh b) : Stress15 b := by
  have a := base b
  have t := (phi_order b).stress
  have q := g.u15.stress a
  intro l h
  cases l with
  | nil => have e := h.exactSize; simp at e
  | cons c l =>
    have m := h.exactSize
    rw [List.length_cons] at m
    have r := h.transverse
    have k := h.ok.tail
    have z : Probe b 15 2 12 13 10 (zo b::l) := by
      have y : Fits b 10 12 12 l := ⟨k,(miss_le _ _).trans (by omega),(miss_le _ _).trans (by omega)⟩
      refine ⟨⟨y.consZ (by decide),le_rfl,?_,?_⟩,?_,h.exactSize⟩
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl|u
      · exact .inl rfl
      exact r x (List.mem_cons_of_mem _ u)
    have u := a.back (q.eval z) (g.vanishSU p)
    have y : Test b 15 3 12 12 10 l :=
      ⟨⟨k,(miss_le _ _).trans (by omega),(miss_le _ _).trans (by omega)⟩,
       le_rfl,by omega,by omega⟩
    have v := (Paid.low (h := 13) (i := 13) a t le_rfl).op_lead a y
      (.real ((rotN b).up (by decide)))
    rw [op_basis] at v
    have x := a.read (a.forward v ((p.xs.fr k.live).up (by omega)))
    rcases r c (List.mem_cons_self ..) with e|e|e <;> subst c
    · exact u
    · rw [resN] at x
      exact a.forward x (a.add u u)
    exact x

end BaseStress

end
end QS.CoreZero.Elim
