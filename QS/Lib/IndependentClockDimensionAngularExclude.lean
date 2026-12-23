module

public import QS.Lib.IndependentClockDimensionReduce
public import QS.Lib.IndependentClockDimensionAngularRank
public import QS.Lib.IndependentClockDimensionMotion

/-! The angular curve admits no first-order lift with a moving b.
Reduce by the normal scale before passing to the ordinary residue.
Only the former operation has to respect differentiation. -/

public section

namespace QS.IndependentClock.Direction

open ActiveClock MomentField Slice

variable {K : Type*} [Field K] [Algebra ℝ K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {D : Derivation ℤ K K} {t b r A L C X E n i : K}

theorem First.exclude (ho : IsOrder o) (hc : Disk.Center (flat ho) B)
    (h : First (controlled ho D) D t b r A L C X E n i)
    (m : Inside (controlled ho D) t b r A L C X E n i)
    (hr : r ≠ 0) (hp : Pivot A L C X E) (hd : ∃ μ ∈ controlled ho D, D r = r*μ)
    (hs : Higher o r 0) (hn : ¬Higher o n 0) (ht : ¬Over B o b) : False := by
  obtain ⟨μ,hm,hm'⟩ := hd
  let R := controlled ho D
  let d := controlledD ho D
  let z : R := ⟨r,m.r⟩
  let M : R := ⟨μ,hm⟩
  obtain ⟨δ,hδ⟩ := reduce_derivation z d ⟨M,Subtype.ext hm'⟩
  let f := reduce z
  have p : Specialize D d δ f z M :=
    ⟨hr,controlledD_apply ho D,hδ,hm',reduce_self z⟩
  let a : R := ⟨_,m.a⟩
  let l : R := ⟨_,m.l⟩
  let c : R := ⟨_,m.c⟩
  let x : R := ⟨_,m.x⟩
  let e : R := ⟨_,m.e⟩
  let w : R := ⟨_,m.b⟩
  let N : R := ⟨_,m.n⟩
  let I : R := ⟨_,m.i⟩
  have q := p.normal (t := ⟨_,m.t⟩) (b := w) (A := a) (L := l) (C := c)
    (X := x) (E := e) (n := N) (i := I) h
  obtain ⟨F,_,π,_,_,hk,_⟩ := (flat ho).residue
  let := (π.comp hc.lift).toAlgebra
  let := charZero_of_injective_ringHom (π.comp hc.lift).injective
  have le : R ≤ (flat ho).ring := fun v hv => ⟨by trivial,Control.bound (D := D) hv⟩
  let j := Subring.inclusion le
  let g := π.comp j
  have hg : ∀ u, g u = 0 ↔ Higher o u.val 0 := fun u => hk (j u)
  have h₀ : ∀ v ∈ Ideal.span ({z} : Set R), g v = 0 := by
    intro v hv
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hv
    rw [map_mul,(hg z).mpr hs,zero_mul]
  let φ := Ideal.Quotient.lift _ g h₀
  have hv : ∀ u, φ u ≠ 0 → IsUnit u := by
    intro u hu
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
    have hu' : ¬Higher o v.val 0 := fun hv => hu ((hg v).mpr hv)
    exact ((controlled_unit ho D v).mpr hu').map f
  have hw : Transcendental B (φ (f w)) := fun ha =>
    ht ((over_iff ho hc π rfl hk (j w)).mpr ha)
  obtain ⟨hN,hX,hI⟩ := q.angular_rank hv hw
  have he : f e = 0 :=
    (((controlled_unit ho D N).mpr hn).map f).mul_left_eq_zero.mp hN
  obtain ⟨ha,hl,hc'⟩ := hI (by rw [he,zero_mul])
  have hz : (1 : Reduction z) ≠ 0 :=
    reduce_nontrivial z (fun hu => (controlled_unit ho D z).mp hu hs)
  have aux (v : R) (h₁ : f v = 0) (h₂ : v.val = 1) : False := by
    rw [show v = 1 from Subtype.ext h₂,map_one] at h₁
    exact hz h₁
  rcases hp with h'|h'|h'|h'|h'
  · exact aux a ha h'
  · exact aux l hl h'
  · exact aux c hc' h'
  · exact aux x hX h'
  · exact aux e he h'

end QS.IndependentClock.Direction
