module

public import QS.Proofs.ZeroJoinHighTerms

/-! Lifting the starting coefficients through both of the scalar tests. -/

@[expose] public section

namespace QS.Meridian.High.Plane

open Set
open scoped ContDiff
noncomputable section

structure Pair (b : Plane) (g : Data b.Q) (G : Data (E3 → ℝ)) : Prop where
  c : b.Coeff g.c G.c
  ci : b.Coeff g.ci G.ci
  δ : b.Coeff g.δ G.δ
  B : b.Coeff g.B G.B
  A : b.Coeff g.A G.A
  H : b.Coeff g.H G.H
  κ : b.Coeff g.κ G.κ
  m : b.Coeff g.m G.m
  α : b.Coeff g.α G.α
  β : b.Coeff g.β G.β
  f : b.Coeff g.f G.f
  py : b.Coeff g.py G.py
  pd : b.Coeff g.pd G.pd
  pu : b.Coeff g.pu G.pu
  bar : b.Coeff g.bar G.bar
  jy : b.Coeff g.jy G.jy
  jd : b.Coeff g.jd G.jd
  ju : b.Coeff g.ju G.ju
  ly : b.Coeff g.ly G.ly
  ld : b.Coeff g.ld G.ld
  lu : b.Coeff g.lu G.lu

theorem lift_terms (b : Plane) : ∃ g, b.Pair g (terms b.f) := by
  have h := invariants b.reg
  obtain ⟨c,hc⟩ := coefficient (b := b) h.c.smooth
  obtain ⟨ci,hci⟩ := coefficient (b := b) h.ci.smooth
  obtain ⟨δ,hδ⟩ := coefficient (b := b) h.δ.smooth
  obtain ⟨B,hB⟩ := coefficient (b := b) h.B.smooth
  obtain ⟨A,hA⟩ := coefficient (b := b) h.A.smooth
  obtain ⟨H,hH⟩ := coefficient (b := b) h.H.smooth
  obtain ⟨κ,hκ⟩ := coefficient (b := b) h.κ.smooth
  obtain ⟨m,hm⟩ := coefficient (b := b) h.m.smooth
  obtain ⟨α,hα⟩ := coefficient (b := b) h.α.smooth
  obtain ⟨β,hβ⟩ := coefficient (b := b) h.β.smooth
  obtain ⟨F,hF⟩ := coefficient (b := b) h.f₀.smooth
  obtain ⟨py,hpy⟩ := coefficient (b := b) h.py.smooth
  obtain ⟨pd,hpd⟩ := coefficient (b := b) h.pd.smooth
  obtain ⟨pu,hpu⟩ := coefficient (b := b) h.pu.smooth
  obtain ⟨bar,hbar⟩ := coefficient (b := b) h.bar.smooth
  obtain ⟨jy,hjy⟩ := coefficient (b := b) h.jy.smooth
  obtain ⟨jd,hjd⟩ := coefficient (b := b) h.jd.smooth
  obtain ⟨ju,hju⟩ := coefficient (b := b) h.ju.smooth
  obtain ⟨ly,hly⟩ := coefficient (b := b) h.ly.smooth
  obtain ⟨ld,hld⟩ := coefficient (b := b) h.ld.smooth
  obtain ⟨lu,hlu⟩ := coefficient (b := b) h.lu.smooth
  exact ⟨⟨c,ci,δ,B,A,H,κ,m,α,β,F,py,pd,pu,bar,jy,jd,ju,ly,ld,lu⟩,
    hc,hci,hδ,hB,hA,hH,hκ,hm,hα,hβ,hF,hpy,hpd,hpu,hbar,hjy,hjd,hju,hly,hld,hlu⟩

structure RowPair (b : Plane) (x : Row b.Q) (y : Row (E3 → ℝ)) : Prop where
  s : b.Coeff x.s y.s
  w : b.Coeff x.w y.w
  u : b.Coeff x.u y.u
  r : b.Coeff x.r y.r

structure BlockPair (b : Plane) (x : Block b.Q) (y : Block (E3 → ℝ)) : Prop where
  d : b.Coeff x.d y.d
  a : b.Coeff x.a y.a
  b₀ : b.Coeff x.b y.b
  i : b.Coeff x.i y.i
  t : b.Coeff x.t y.t
  m : b.Coeff x.m y.m

abbrev T (b : Plane) := b.meter.dq.d false
abbrev X (b : Plane) := b.meter.dq.d true

variable {b : Plane} {g : Data b.Q} {G : Data (E3 → ℝ)}

namespace Pair

variable (h : b.Pair g G)
include h

theorem bounded (t : b.meter.Parameter) : g.Bounded t.scale :=
  ⟨h.c.bounded t,h.ci.bounded t,h.δ.bounded t,h.B.bounded t,h.A.bounded t,h.H.bounded t,
    h.κ.bounded t,h.m.bounded t,h.α.bounded t,h.β.bounded t,h.f.bounded t,
    h.py.bounded t,h.pd.bounded t,h.pu.bounded t,h.bar.bounded t,h.jy.bounded t,
    h.jd.bounded t,h.ju.bounded t,h.ly.bounded t,h.ld.bounded t,h.lu.bounded t⟩

theorem γ : b.Coeff g.γ G.γ := (h.A.mul h.H).mul h.c
theorem J : b.Coeff g.J G.J := (h.ci.mul h.β).mul h.f
theorem M : b.Coeff g.M G.M := h.ci.mul (h.m.neg.sub (h.ju.mul h.B))
theorem I : b.Coeff g.I G.I := h.δ.mul h.B
theorem U₁ : b.Coeff g.U₁ G.U₁ := (h.f.mul h.pd).add h.m
theorem U₂ : b.Coeff (g.U₂ b.T) (G.U₂ (along b.f.T)) := h.f.T.add (h.f.mul h.pu)
theorem V₁ : b.Coeff g.V₁ G.V₁ := ((h.B.mul h.ju).add (h.pd.mul h.f)).sub h.m

theorem C : b.Coeff (g.C b.T) (G.C (along b.f.T)) :=
  ((h.B.mul h.jd).sub (h.c.mul h.B).T).add ((h.pu.mul h.c).mul h.B)
theorem CY : b.Coeff (g.CY b.T) (G.CY (along b.f.T)) :=
  (h.f.mul h.B).T.neg.sub (h.U₂.mul h.B)
theorem CE : b.Coeff g.CE G.CE := ((h.M.mul h.c).sub h.U₁).sub h.m

theorem Δ : b.Coeff g.Δ G.Δ := (h.β.mul h.J).sub ((h.γ.mul h.γ).mul h.B)
theorem dd : b.Coeff g.dd G.dd := (h.γ.mul h.A).mul h.H
theorem du : b.Coeff g.du G.du := (h.β.neg.mul h.A).mul h.H

theorem block : b.BlockPair (g.block b.T) (G.block (along b.f.T)) :=
  ⟨h.Δ,((h.C.mul h.dd).add (h.V₁.mul h.du)).add (h.pu.mul h.Δ),
    h.A.mul (((((h.V₁.mul h.c).mul h.B).mul h.dd).add
      ((h.C.mul h.f).mul h.du)).add ((h.V₁.sub h.m).mul h.Δ)),
    h.I.mul h.Δ,h.pu.mul h.Δ,(h.A.neg.mul h.m).mul h.Δ⟩

theorem x : b.Coeff (g.x b.T) (G.x (along b.f.T)) :=
  (((h.J.mul h.C).add ((((h.H.mul h.A).mul h.V₁).mul h.c).mul h.B)).add
    (h.CY.mul h.β)).add ((h.CE.mul h.γ).mul h.B)
theorem v : b.Coeff (g.v b.T) (G.v (along b.f.T)) :=
  (((h.J.mul h.V₁).add (((h.H.mul h.A).mul h.C).mul h.f)).add
    (h.CY.mul h.γ)).add (h.CE.mul h.J)
theorem quad : b.Coeff (g.quad b.T) (G.quad (along b.f.T)) :=
  (h.J.mul h.x.sq).sub ((h.β.mul h.B).mul h.v.sq)

end Pair

namespace RowPair

variable {u : Block b.Q} {v : Block (E3 → ℝ)} {x y : Row b.Q} {X Y : Row (E3 → ℝ)}
  {j k : b.Q} {J K : E3 → ℝ}

theorem next (h : b.RowPair x X) (l : b.BlockPair u v) :
    b.RowPair (x.next b.T u) (X.next (along b.f.T) v) :=
  ⟨((l.d.mul h.s.T).add (h.s.mul l.a)).add (h.w.mul l.b₀),
    (l.d.mul h.w.T).add (h.w.mul l.t),
    ((l.d.mul h.u.T).add (h.s.mul l.i)).add (h.r.mul l.m),
    (l.d.mul h.r.T).add (h.w.mul l.i)⟩

theorem left (h : b.RowPair x X) (l : b.RowPair y Y) (hj : b.Coeff j J) (hk : b.Coeff k K) :
    b.Coeff (Row.left j k x y) (Row.left J K X Y) :=
  (h.u.mul ((hj.mul l.w).sub (hk.mul l.s))).sub (l.u.mul ((hj.mul h.w).sub (hk.mul h.s)))

theorem right (h : b.RowPair x X) (l : b.RowPair y Y) (hj : b.Coeff j J) :
    b.Coeff (Row.right j x y) (Row.right J X Y) :=
  hj.mul ((h.u.mul l.r).sub (l.u.mul h.r))

end RowPair

theorem Pair.obs (h : b.Pair g G) :
    b.Coeff (g.obs b.T) (G.obs (along b.f.T)) := by
  have hp : b.RowPair (Row.initial g.J g.H) (Row.initial G.J G.H) :=
    ⟨h.J,h.H,.zero,.zero⟩
  have q := hp.next h.block
  have l := q.next h.block
  have k := l.next h.block
  exact ((q.left l h.J h.H).mul (q.right k h.J)).sub
    ((q.right l h.J).mul (q.left k h.J h.H))

end
end QS.Meridian.High.Plane
