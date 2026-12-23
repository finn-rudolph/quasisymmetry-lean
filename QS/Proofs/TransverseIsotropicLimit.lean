module

public import QS.Proofs.TransverseIsotropicSystem
public import QS.Proofs.TransverseAlgProjective
import QS.Proofs.AlgIsotropicPlace
import QS.Lib.ParticularPlaceCurve
import Mathlib.Tactic.Ring

/-! A place of `TransverseKernelRigidity` restricts to the same constant field as in
`ParticularAlgebraicity`. The signed closure argument only needs its order and the given face. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open QS.ParticularAlg

noncomputable section

variable [CharZero LField] {z : Jet LField} {J : LField} {v : QS.MixedArc.Place LField}

theorem scalar_base (hj : J^2 = -1) (z : Jet LField) {x : LField}
    (hx : x ∈ base z.K) : x ∈ z.base J := by
  change x ∈ PressurePlace.realField (IntermediateField.adjoin ℂ {z.K}) at hx
  rw [PressurePlace.adjoin_C] at hx
  suffices IntermediateField.adjoin ℝ ({PressurePlace.ii,z.K} : Set LField) ≤ z.base J from this hx
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.insert_subset_iff,Set.singleton_subset_iff]
  refine ⟨?_,IntermediateField.subset_adjoin ℝ _ (by simp)⟩
  have m : J ∈ z.base J := IntermediateField.subset_adjoin ℝ _ (by simp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (PressurePlace.complexConst.I_sq.trans hj.symm) with h|h
  · rw [h]; exact m
  rw [h]; exact neg_mem m

def over (hj : J^2 = -1) (q : Generic z J v) : QS.ParticularAlg.Fast.Branch.Place z.K z.G :=
  ⟨v.ord,v.ho,fun x hx => q.unit x (scalar_base hj z hx),q.pole⟩

theorem over_y (h : Path z) (hj : J^2 = -1) (q : Generic z J v) :
    (over hj q).Small (Signed.y z) := by
  let w := over hj q
  have m : z.K ∈ base z.K := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  by_cases hz : z.K = 0
  · left; rw [Signed.y,hz,zero_div]
  right
  change 0 < w.o (Signed.y z)
  rw [Signed.y,w.order.div hz h.spin,w.trivial _ m hz,w.pole]
  norm_num

/-- Keep the passage between the unsigned and signed charts independent
of the differential structure and the choice of subalgebra. -/
theorem chart_limit {A : Type} [CommRing A] [Algebra ℂ A]
    {p : AngularHOne.Frame A} (gen : QS.Isotropic.Generates p)
    (φ : A →ₐ[ℂ] QS.ParticularAlg.Germ) (exclude : ∀ Q : Ideal A, Q.IsPrime → p.tilt ≤ Q → p.x ∈ Q)
    {k G : LField} (w : QS.ParticularAlg.Fast.Branch.Place k G) (hw : w.o = v.ord)
    (d : Fast.Chart LField) (j : LField) (hj : j ∈ base k) (sq : j^2 = -1)
    (bd : d.bounded v) (iso : d.iso v j)
    (x : φ p.x = d.x) (t : φ p.t = j*d.t) (a : φ p.a = d.a)
    (b : φ p.b = -j*d.b) (s : φ p.s = -j*d.s)
    (hy : w.Small (φ p.y)) (hc : w.Small (φ p.c)) (hl : φ p.l ∈ base k) :
    v.Small d.x 0 := by
  obtain ⟨hx,_,ht,ha,hb,hs⟩ := bd
  obtain ⟨ang,spin,conic,acc⟩ := iso
  have g := QS.Isotropic.finite_iso (v := w) gen φ exclude hj sq t b s
  have hl' := w.bounded hl
  simp only [x,a,QS.ParticularAlg.Fast.Branch.Place.Small,hw] at g hc hy hl'
  exact g hx ht ha hb hs hy hc hl' ang spin conic acc

theorem Signed.limit (u : Signed z) (h : Path z)
    (w : QS.ParticularAlg.Fast.Branch.Place z.K z.G)
    (hc : w.Small (Signed.c z)) (hy : w.Small (Signed.y z))
    (p : Dominant z v) (hw : w.o = v.ord)
    (a : (Fast.chart z z.p).iso v u.i) (r : QS.Isotropic.Rigid) : v.Small (z.X/z.p) 0 := by
  have hl : Signed.l z ∈ base z.K :=
    inv_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))
  exact chart_limit (u.motion h).gen u.R.val (fun _ => u.tilted_prime h r)
    w hw (Fast.chart z z.p) u.i ((base z.K).algebraMap_mem _) u.square p.bound a
    rfl rfl rfl rfl rfl hy hc hl

theorem limit (h : Path z) (hj : J^2 = -1) (q : Generic z J v)
    (p : Dominant z v) {j : LField} (e : j = J ∨ j = -J)
    (a : (Fast.chart z z.p).iso v j) (r : QS.Isotropic.Rigid) : v.Small (z.X/z.p) 0 := by
  have sj : j^2 = -1 := by
    rcases e with rfl|rfl
    · exact hj
    rw [show (-J)^2 = J^2 by ring,hj]
  obtain ⟨k,hk⟩ := scalar_I sj
  have sk : k^2 = -1 := by
    apply (algebraMap ℂ LField).injective
    rw [map_pow,hk,sj,map_neg,map_one]
  let u : Signed z := ⟨k,sk,p.ne⟩
  have hc : (over hj q).Small (Signed.c z) := by
    right
    change 0 < v.ord (Signed.c z)
    rw [Signed.c,v.ho.inv p.ne,neg_pos]
    exact p.pole
  refine u.limit h (over hj q) hc (over_y h hj q) p rfl ?_ r
  rwa [show u.i = j from hk]

end
end QS.RankTransverse.V.Fast.Angle
