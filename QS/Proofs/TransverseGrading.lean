module

public import QS.Proofs.TransverseGradingCenter
public import QS.Proofs.TransverseGradingDimension
public import QS.Proofs.TransverseGradingEmbedding
public import QS.Proofs.TransverseGradingInjection
public import QS.Proofs.TransverseAlgBranch

/-! Take the positive grading on a minimal component through the supplied section. Read just the
coefficient of the angular order there. The parameter and that coordinate certify injectivity
on the surface, allowing passage to the whole orbit field. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.ParticularAlg.Fast.Branch QS.RankMixed.MixedArc LaurentSeries

noncomputable section

def Site.frame {E K : Type} [Field E] [CharZero E] [Algebra ℝ E] [Algebra ℂ E] [Field K]
    [Algebra ℂ K] {z : Jet E} {B : Subalgebra ℂ E} (w : Site z B) (h : Correct z) (hs : Two B)
    (g : Fixed.Grading (w.point h hs) K) : Frame g.F where
  L := g.b.L
  x := g.series w.XX
  v := g.series w.speed
  u := g.series w.U
  regular := ⟨g.regular _,g.regular _,g.regular _⟩
  center := by
    have e (a : B) : a - algebraMap ℂ B (w.χ a) ∈ (w.point h hs).m := by
      change w.χ (a - algebraMap ℂ B (w.χ a)) = 0
      rw [map_sub,w.χ.commutes]; exact sub_self _
    refine ⟨?_,?_,?_⟩
    · rw [g.origin (e _),w.centers.1,map_zero]
    · rw [g.origin (e _),w.centers.2.1,map_one]
    · rw [g.origin (e _),w.centers.2.2,map_zero]
  first := ⟨g.first _,g.first _,g.first _⟩
  nil i := ⟨g.nil _ i,g.nil _ i,g.nil _ i⟩

variable [CharZero LField] {z : Jet LField} {B : Subalgebra ℂ LField} {J : LField}

theorem Curve.visit {w : Site z B} {h : Path z} (q : Curve w h) (hs : Two B) :
    Visit h.toCorrect h.closed := by
  let _ := w.finite
  let _ := Algebra.FiniteType.isNoetherianRing ℂ B
  let f := q.sectionMap hs
  have he : (w.point h.toCorrect hs).D w.Z = w.Z := w.eigen h.toCorrect h.changeK
  have hn : w.Z ≠ 0 := fun e => w.nz h.toCorrect (congrArg Subtype.val e)
  obtain ⟨L,hL,hA,g,hz,hk⟩ := f.component (w.positive h.toCorrect hs) hn he
  have ep := g.parameter w.Z hz he
  have inj := f.faithful hs g hk (Z := w.Z) (U := w.U) (by rw [ep]; exact mon_ne)
    (q.killed hs) (q.angular hs)
  let v := w.frame (K := L) h.toCorrect hs g
  have zero : f.hom g.b.z = 0 := by rw [← hz,f.hom_embed]; exact q.killed hs
  obtain ⟨θ,hθ⟩ := f.projection g hk zero w.U w.speed (q.angular hs) v rfl rfl rfl
  let _ : Algebra ℝ g.F := ((algebraMap ℂ g.F).comp (algebraMap ℝ ℂ)).toAlgebra
  let _ : IsScalarTower ℝ ℂ g.F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : CharZero g.F⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℝ g.F⸨X⸩).injective
  obtain ⟨φ,hφ⟩ := embedding w g.series ep h inj v rfl rfl rfl g.step
  exact ⟨g.F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    v,Section.regularRing g,φ,hφ,f.r,θ,hθ⟩

theorem visit (h : Path z) (hj : J^2 = -1)
    (hs : z.orbit ≤ closure (pairBase J z.K z.G)) (hf : Center z J) :
    Visit h.toCorrect h.closed := by
  obtain ⟨B,w,⟨q⟩⟩ := chart h hj hf
  exact q.visit (w.two h hj hs)

end

end QS.RankTransverse.V.Fast.Grading
