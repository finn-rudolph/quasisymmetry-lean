module

public import QS.Lib.IndependentClockSupportVariation
import Mathlib.Tactic.Ring

/-! The three first variations. In Q and M the four product slots
are varied separately. At zero spin they can therefore be compared
at twice the first possible spin degree. -/

@[expose] public section

namespace QS.ClockExclusion.Support.Core

open Expansion (World entry)

noncomputable section

variable {K : Type*} [CommRing K]

def dq (U G P du dd dg dp dw dl : K) :=
  2*dd + dg*(-4*U-2) - 4*G*du + 8*dw - 16*(du*P+U*dp) - 4*dp - 6*du + 8*dl

def dc (E U D T V A du dd dt dv da : K) :=
  -6*da + 108*E*dt + 3*T^2*dt*(-48*U-72) - 48*T^3*du +
  2*T*dt*(96*A-192*U*V-204*V) + T^2*(96*da-192*(du*V+U*dv)-204*dv) +
  dt*(48*D+48*U^2-132*U+96*V^2+54) + T*(48*dd+96*U*du-132*du+192*V*dv) +
  dv*(12*U-6) + 12*V*du

def dm (E r U D G P W L du dd dg dp dw dl : K) :=
  r*(-18*dg-72*dp-18*du) + 1260*E*dg +
  2*G*dg*(-96*D+384*U^2-984*U-600) + G^2*(-96*dd+768*U*du-984*du) +
  dg*(1488*W-3552*U*P-1056*P) + G*(1488*dw-3552*(du*P+U*dp)-1056*dp) +
  dg*(420*D+432*U^2-1236*U+2256*L+594) + G*(420*dd+864*U*du-1236*du+2256*dl) -
  36*dw + 216*(du*P+U*dp) + 60*dp + 72*U*du + 12*du

variable {i k : ℕ} {n : ℤ} {s : Probe i n} {M : Type} [Field M] [CharZero M]
  {E r F U D T V A G P W L du dd dt dv da dg dp dw dl : M}
  {x y t v a g p w l : World M}

theorem read_q (hx : Var s k x U du) (hy : Var s k y D dd)
    (hg : Var s k g G dg) (hp : Var s k p P dp) (hw : Var s k w W dw)
    (hl : Var s k l L dl) (E : M) :
    entry (q (scalar E) x y g p w l) i n k = dq U G P du dd dg dp dw dl := by
  let z (m : ℕ) [m.AtLeastTwo] := Var.num (M := M) s k m
  have h := ((z 2).mul hy).add ((z 6).mul (Var.const s k E))
  have h := (h.add (hg.mul ((((z 4).neg).mul hx).sub (z 2)))).add ((z 8).mul hw)
  have h := ((h.sub (((z 16).mul hx).mul hp)).sub ((z 4).mul hp)).sub ((z 6).mul hx)
  have h := (h.add ((z 8).mul hl)).add (z 3)
  unfold q dq
  rw [h.read]
  ring

theorem read_c (hx : Var s k x U du) (hy : Var s k y D dd)
    (ht : Var s k t T dt) (hv : Var s k v V dv) (ha : Var s k a A da) (E : M) :
    entry (c (scalar E) x y t v a) i n k = dc E U D T V A du dd dt dv da := by
  let z (m : ℕ) [m.AtLeastTwo] := Var.num (M := M) s k m
  have h := ((z 6).neg.mul ha).add (((z 108).mul (Var.const s k E)).mul ht)
  have h := h.add (ht.cube.mul (((z 48).neg.mul hx).sub (z 72)))
  have h := h.add (ht.sq.mul ((((z 96).mul ha).sub (((z 192).mul hx).mul hv)).sub
    ((z 204).mul hv)))
  have h := h.add (ht.mul (((((z 48).mul hy).add ((z 48).mul hx.sq)).sub ((z 132).mul hx)
    ).add ((z 96).mul hv.sq) |>.add (z 54)))
  have h := h.add (hv.mul (((z 12).mul hx).sub (z 6)))
  unfold c dc
  rw [h.read]
  ring

theorem read_m (hx : Var s k x U du) (hy : Var s k y D dd)
    (hg : Var s k g G dg) (hp : Var s k p P dp) (hw : Var s k w W dw)
    (hl : Var s k l L dl) (E r F : M) :
    entry (m (scalar E) (scalar r) (scalar F) x y g p w l) i n k =
      dm E r U D G P W L du dd dg dp dw dl := by
  let z (j : ℕ) [j.AtLeastTwo] := Var.num (M := M) s k j
  have he := Var.const s k E
  have h := (Var.const s k r).mul ((((((z 18).mul he).sub ((z 18).mul hg)).sub
    ((z 72).mul hp)).sub ((z 18).mul hx)).add (z 9))
  have h := (h.add ((z 108).mul he.sq)).add (((z 1260).mul he).mul hg)
  have h := h.add (hg.sq.mul (((((z 96).neg.mul hy).add ((z 384).mul hx.sq)).sub
    ((z 984).mul hx)).sub (z 600)))
  have h := h.add (hg.mul ((((z 1488).mul hw).sub (((z 3552).mul hx).mul hp)).sub
    ((z 1056).mul hp)))
  have h := h.add (hg.mul ((((((z 420).mul hy).add ((z 432).mul hx.sq)).sub ((z 1236).mul hx)
    ).add ((z 2256).mul hl)).add (z 594)))
  have h := ((h.sub ((z 36).mul hw)).add (((z 216).mul hx).mul hp)).add ((z 60).mul hp)
  have h := (h.add ((z 36).mul hx.sq)).add ((z 12).mul hx)
  have h := (h.sub ((z 144).mul (Var.const s k F))).sub (z 3)
  unfold m dm
  rw [h.read]
  ring

end
end QS.ClockExclusion.Support.Core
