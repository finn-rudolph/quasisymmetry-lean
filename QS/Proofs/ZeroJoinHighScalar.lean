module

public import QS.Proofs.ZeroJoinHighReal

/-! Specialize the two scalar tests to the real jets. This follows the same product and derivative rules as ZeroJoinHighLift. -/

@[expose] public section

namespace QS.Meridian.High.Point

variable {A₀ : ℝ}

open Set
open scoped ContDiff
noncomputable section

structure Pair (b : Point A₀) (g : Data b.Q) (G : Data (E3 → ℝ)) : Prop where
  c : b.Rel g.c G.c
  ci : b.Rel g.ci G.ci
  δ : b.Rel g.δ G.δ
  B : b.Rel g.B G.B
  A : b.Rel g.A G.A
  H : b.Rel g.H G.H
  κ : b.Rel g.κ G.κ
  m : b.Rel g.m G.m
  α : b.Rel g.α G.α
  β : b.Rel g.β G.β
  f : b.Rel g.f G.f
  py : b.Rel g.py G.py
  pd : b.Rel g.pd G.pd
  pu : b.Rel g.pu G.pu
  bar : b.Rel g.bar G.bar
  jy : b.Rel g.jy G.jy
  jd : b.Rel g.jd G.jd
  ju : b.Rel g.ju G.ju
  ly : b.Rel g.ly G.ly
  ld : b.Rel g.ld G.ld
  lu : b.Rel g.lu G.lu

def data (b : Point A₀) : Data b.Q :=
  let h := invariants b.reg
  ⟨b.ofFun h.c.smooth,b.ofFun h.ci.smooth,b.ofFun h.δ.smooth,
    b.ofFun h.B.smooth,b.ofFun h.A.smooth,b.ofFun h.H.smooth,
    b.ofFun h.κ.smooth,b.ofFun h.m.smooth,b.ofFun h.α.smooth,
    b.ofFun h.β.smooth,b.ofFun h.f₀.smooth,b.ofFun h.py.smooth,
    b.ofFun h.pd.smooth,b.ofFun h.pu.smooth,b.ofFun h.bar.smooth,
    b.ofFun h.jy.smooth,b.ofFun h.jd.smooth,b.ofFun h.ju.smooth,
    b.ofFun h.ly.smooth,b.ofFun h.ld.smooth,b.ofFun h.lu.smooth⟩

theorem pair (b : Point A₀) : b.Pair b.data (terms b.f) :=
  have h := invariants b.reg
  ⟨b.rel h.c.smooth,b.rel h.ci.smooth,b.rel h.δ.smooth,
    b.rel h.B.smooth,b.rel h.A.smooth,b.rel h.H.smooth,
    b.rel h.κ.smooth,b.rel h.m.smooth,b.rel h.α.smooth,
    b.rel h.β.smooth,b.rel h.f₀.smooth,b.rel h.py.smooth,
    b.rel h.pd.smooth,b.rel h.pu.smooth,b.rel h.bar.smooth,
    b.rel h.jy.smooth,b.rel h.jd.smooth,b.rel h.ju.smooth,
    b.rel h.ly.smooth,b.rel h.ld.smooth,b.rel h.lu.smooth⟩

structure RowPair (b : Point A₀) (x : Row b.Q) (y : Row (E3 → ℝ)) : Prop where
  s : b.Rel x.s y.s
  w : b.Rel x.w y.w
  u : b.Rel x.u y.u
  r : b.Rel x.r y.r

structure BlockPair (b : Point A₀) (x : Block b.Q) (y : Block (E3 → ℝ)) : Prop where
  d : b.Rel x.d y.d
  a : b.Rel x.a y.a
  b₀ : b.Rel x.b y.b
  i : b.Rel x.i y.i
  t : b.Rel x.t y.t
  m : b.Rel x.m y.m

variable {b : Point A₀} {g : Data b.Q} {G : Data (E3 → ℝ)}

namespace Pair

variable (h : b.Pair g G)
include h

theorem γ : b.Rel g.γ G.γ := (h.A.mul h.H).mul h.c
theorem J : b.Rel g.J G.J := (h.ci.mul h.β).mul h.f
theorem M : b.Rel g.M G.M := h.ci.mul (h.m.neg.sub (h.ju.mul h.B))
theorem I : b.Rel g.I G.I := h.δ.mul h.B
theorem U₁ : b.Rel g.U₁ G.U₁ := (h.f.mul h.pd).add h.m
theorem U₂ : b.Rel (g.U₂ b.T) (G.U₂ (along b.f.T)) := h.f.T.add (h.f.mul h.pu)
theorem V₁ : b.Rel g.V₁ G.V₁ := ((h.B.mul h.ju).add (h.pd.mul h.f)).sub h.m

theorem C : b.Rel (g.C b.T) (G.C (along b.f.T)) :=
  ((h.B.mul h.jd).sub (h.c.mul h.B).T).add ((h.pu.mul h.c).mul h.B)
theorem CY : b.Rel (g.CY b.T) (G.CY (along b.f.T)) :=
  (h.f.mul h.B).T.neg.sub (h.U₂.mul h.B)
theorem CE : b.Rel g.CE G.CE := ((h.M.mul h.c).sub h.U₁).sub h.m

theorem Δ : b.Rel g.Δ G.Δ := (h.β.mul h.J).sub ((h.γ.mul h.γ).mul h.B)
theorem dd : b.Rel g.dd G.dd := (h.γ.mul h.A).mul h.H
theorem du : b.Rel g.du G.du := (h.β.neg.mul h.A).mul h.H

theorem block : b.BlockPair (g.block b.T) (G.block (along b.f.T)) :=
  ⟨h.Δ,((h.C.mul h.dd).add (h.V₁.mul h.du)).add (h.pu.mul h.Δ),
    h.A.mul (((((h.V₁.mul h.c).mul h.B).mul h.dd).add
      ((h.C.mul h.f).mul h.du)).add ((h.V₁.sub h.m).mul h.Δ)),
    h.I.mul h.Δ,h.pu.mul h.Δ,(h.A.neg.mul h.m).mul h.Δ⟩

theorem x : b.Rel (g.x b.T) (G.x (along b.f.T)) :=
  (((h.J.mul h.C).add ((((h.H.mul h.A).mul h.V₁).mul h.c).mul h.B)).add
    (h.CY.mul h.β)).add ((h.CE.mul h.γ).mul h.B)
theorem v : b.Rel (g.v b.T) (G.v (along b.f.T)) :=
  (((h.J.mul h.V₁).add (((h.H.mul h.A).mul h.C).mul h.f)).add
    (h.CY.mul h.γ)).add (h.CE.mul h.J)
theorem quad : b.Rel (g.quad b.T) (G.quad (along b.f.T)) :=
  (h.J.mul (h.x.pow 2)).sub ((h.β.mul h.B).mul (h.v.pow 2))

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

theorem left (h : b.RowPair x X) (l : b.RowPair y Y) (hj : b.Rel j J) (hk : b.Rel k K) :
    b.Rel (Row.left j k x y) (Row.left J K X Y) :=
  (h.u.mul ((hj.mul l.w).sub (hk.mul l.s))).sub (l.u.mul ((hj.mul h.w).sub (hk.mul h.s)))

theorem right (h : b.RowPair x X) (l : b.RowPair y Y) (hj : b.Rel j J) :
    b.Rel (Row.right j x y) (Row.right J X Y) :=
  hj.mul ((h.u.mul l.r).sub (l.u.mul h.r))

end RowPair

theorem Pair.obs (h : b.Pair g G) :
    b.Rel (g.obs b.T) (G.obs (along b.f.T)) := by
  have hp : b.RowPair (Row.initial g.J g.H) (Row.initial G.J G.H) :=
    ⟨h.J,h.H,.zero,.zero⟩
  have q := hp.next h.block
  have l := q.next h.block
  have k := l.next h.block
  exact ((q.left l h.J h.H).mul (q.right k h.J)).sub
    ((q.right l h.J).mul (q.left k h.J h.H))

end
end QS.Meridian.High.Point
