module

public import QS.Proofs.CoreZeroGainTilt

/-! Ordinary differential order suffices for bounds. Only the
vanishing conclusion uses the finer anisotropic order. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

namespace Track

variable {q : Basis} (t : Track q)

def Box (f : Field) (n : ℕ) : Prop :=
  ∀ i j k, i+j+k ≤ n → Bound (t.out f i j k)

namespace Box

variable {t} {n l : ℕ} {f g : Field}

theorem trim (b : t.Box f n) (h : l ≤ n) : t.Box f l :=
  fun _ _ _ e => b _ _ _ (e.trans h)

theorem sized (b : t.Box f n) (h : l ≤ n) : t.Sized f l :=
  fun _ _ _ e => b _ _ _ (by unfold wt at *; omega)

theorem far (b : t.Box f 12) {T : Signal} (h : Small T) : t.Far f T 9 :=
  fun i j k l => h.mul (b i j k (by unfold wt at *; omega))

theorem sum (b : t.Box f n) (v : t.Box g n) (hf : q.Smooth f) (hg : q.Smooth g) :
    t.Box (f+g) n :=
  fun i j k l => ((b i j k l).add (v i j k l)).congr (t.add hf hg i j k).symm

theorem x (b : t.Box f (n+1)) (hf : q.Smooth f) : t.Box (dir q.X f) n := by
  intro i j k l
  refine Bound.congr ?_ (t.out_X hf i j k).symm
  exact (b _ _ _ (by omega)).sub ((b i j k (by omega)).nsmul j)

theorem y (b : t.Box f (n+1)) (hf : q.Smooth f) : t.Box (dir q.Y f) n := by
  intro i j k l
  apply (b i (j+1) k (by omega)).congr
  filter_upwards [t.mem] with v hv
  simp only [out,raw,q.jetY hf i j k hv]

theorem d (b : t.Box f (n+1)) : t.Box (dir q.D f) n := by
  intro i j k l
  unfold out raw
  rw [q.innerD]
  exact b i j (k+1) (by omega)

end Box
end Track

namespace Patch.Travel

variable {c : Patch} (a : c.Travel)

structure Input : Prop where
  u : a.track.Box c.m.u 13
  w : a.track.Box c.m.w 13
  h : a.track.Box c.m.h 13
  f : Motion.negligible a.track (c.m.rowF c.g c.k) 10
  g : Motion.negligible a.track (c.m.rowG c.g c.k) 10
  e : Motion.negligible a.track (c.m.rowE c.g c.k) 11

def Van (f : Field) : Prop := Small (fun v => a.scale v.1 * f (a.track.point v))

theorem dies (p : a.Input) (i j k) (l : wt i j k ≤ 9) :
    Small (a.track.out c.m.u i j k) ∧ Small (a.track.out c.m.w i j k) ∧
      Small (a.track.out c.m.h i j k) := by
  obtain ⟨T,ht,hg,hk⟩ := a.common
  have y : a.Sized 9 := ⟨p.u.sized (by decide),p.w.sized (by decide),p.h.sized (by decide)⟩
  have u := p.u.x c.m.su (n := 12)
  have v := p.w.x c.m.sw (n := 12)
  have ha : a.track.Box c.m.A 12 :=
    u.sum (p.u.trim (by decide)) (c.basis.dir_smooth c.m.su c.basis.sx) c.m.su
  have hw := v.sum (p.w.trim (by decide)) (c.basis.dir_smooth c.m.sw c.basis.sx) c.m.sw
  have hb : a.track.Box c.m.B 12 :=
    (p.u.y c.m.su).sum hw (c.basis.dir_smooth c.m.su c.basis.sy)
      ((c.basis.dir_smooth c.m.sw c.basis.sx).add c.m.sw)
  have hc : a.track.Box c.m.C 12 := p.w.y c.m.sw
  have hf : a.track.Box c.m.F 12 :=
    (p.h.x c.m.sh).sum p.u.d (c.basis.dir_smooth c.m.sh c.basis.sx)
      (c.basis.dir_smooth c.m.su c.basis.sd)
  have hh : a.track.Box c.m.G 12 :=
    (p.h.y c.m.sh).sum p.w.d (c.basis.dir_smooth c.m.sh c.basis.sy)
      (c.basis.dir_smooth c.m.sw c.basis.sd)
  have s : c.m.Scaled a.track 9 T c.g c.k :=
    ⟨c.free,c.sg,c.sk,hg,hk,y.u,y.w,(ha.sum ha c.m.sA c.m.sA).far ht,hb.far ht,
      (hc.sum hc c.m.sC c.m.sC).far ht,hf.far ht,hh.far ht,p.f,p.g,p.e⟩
  exact Motion.shrink s (a.circuit y) a.height (a.clock y) _ _ _ l

theorem vanish (p : a.Input) {f : Field} (h : c.m.Span 9 f) : a.Van f := by
  induction h with
  | input h =>
    obtain ⟨i,j,k,l,e⟩ := h
    have b := a.dies p i j k l
    rcases e with rfl|rfl|rfl
    · exact b.1
    · exact b.2.1
    · exact b.2.2
  | sum _ _ u v =>
    apply (Small.add u v).congr
    filter_upwards with v
    exact (mul_add _ _ _).symm
  | mul s _ u =>
    apply (right_small (a.near.raw_bound s 0 0 0) u).congr
    filter_upwards with v
    exact mul_left_comm _ _ _
  | congr _ _ e u =>
    apply Small.congr u
    filter_upwards [a.track.mem] with v hv
    rw [e hv]

end Patch.Travel
end
end QS.CoreZero.Cylinder
