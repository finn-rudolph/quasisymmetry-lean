module

public import QS.Statements.RankOneDisk_witness
public import QS.Proofs.RankOneDiskWitnessSection
import QS.Proofs.RankOneDiskWitnessFrame
import QS.Lib.RankGaugeAssembly
import QS.Lib.RankDiskPhysical
import QS.Proofs.PrimitiveRankProjection

/-! Construct a physical disk with a prescribed condition on its height function.
The longitude shift of `RankOneDisk` preserves physical height because rotations do. -/

namespace QS.RankOneDiskWitness

open RankDisk RankDisk.Gauge RankOne CoreExample FillingExample RotationExample Filter Topology

variable {A : Axi} {p₀ : ℝ} {s : Setup A p₀} {R : Product s.input}

private theorem height_eq (R : Product s.input) (T : Plane → Plane) :
    (fun p => 1 * R.height (T p)) = A.psi ∘ (R.sec ∘ T) := by
  funext p
  rw [Product.height,s.label,one_mul,show s.input.A₀ = 1 from rfl,div_one]
  rfl

private theorem shifted {D : Plan R} (C : Shift D) (r : ℝ)
    (h : ∀ᶠ x : ℝ in 𝓝 0, D.sectionMap (x,0) 2 = 0) (l : ℝ) :
    ∀ᶠ x : ℝ in 𝓝 0, (C.disk r).X (l,x,0) 2 = 0 := by
  have ht : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  filter_upwards [h, ht.eventually D.to_disk] with x hx hm
  change (s.input.ε • D.d • R.W (C.phase (l,x,0), D.T (x,0))) 2 = 0
  rw [PrimitiveRank.product_shift R.prod hm]
  change ((1:ℝ) • D.d • rotatePoint 0 north _ (D.sectionMap (x,0))) 2 = 0
  rw [one_smul,PiLp.smul_apply,smul_eq_mul,rotatePoint_apply2,hx,mul_zero]

/-- The extra jet information is preserved on the actual disk with all rows. -/
public theorem unit_control {n : E3 → E3}
    (hA : A.Good) (hd : A.d0 1 = 0)
    (hfill : HasRankOneFilling A.psi n p₀)
    (hsig : HasPrimitiveSignature Γ (cross north) A.psi 1 1)
    (extra : (Plane → ℝ) → Prop)
    (hgauge : ∀ S : Plane → E3, Meridian A S → (∀ᶠ x : ℝ in 𝓝 0, S (x,0) 2 = 0) →
      Gauged (A.psi ∘ S) ∧ extra (A.psi ∘ S)) :
    ∃ d : Disk, UnitControl A.psi n p₀ d ∧ Gauged d.H ∧ extra d.H := by
  obtain ⟨W,b,hb,hq,hf,hc,hr,hh⟩ := hfill
  let s : Setup A p₀ := ⟨hA,hd,W,b,hq,hf,hc,hsig⟩
  obtain ⟨R,hG,hP⟩ := s.product
  obtain ⟨T,ht,hm⟩ := coordinates R
  have hg := hgauge _ ht.meridian hm
  rw [← height_eq R T] at hg
  let D : Plan R :=
    { d := 1
      T := T
      pos := one_pos
      smooth := ht.smooth
      zero := ht.zero
      strength := ht.strength
      area := ht.area.mono fun p hp => by rw [one_pow,one_mul]; exact hp
      normal := hg.1 }
  obtain ⟨C⟩ := shift_exists D
  obtain ⟨r,hl⟩ := C.radius
  let d := C.disk r
  have hunit : D.units = ⟨1,1⟩ := by rw [Plan.units,s.unit]
  have hcov := hl.covers
  rw [hunit] at hcov
  have hrows : d.HasRows := hasRows_of_isStrengthDisk hcov.disk D.normal.1 D.normal.2
  have ha : d.a = fun _ => 1 := by
    change (fun t => R.G (1 / 1 * t) / 1) = _
    simp [hG]
  have hp : d.p = fun t => p₀ - t := by
    change (fun t => R.P (1 / 1 * t) / s.input.b ^ 2) = _
    simp [hP,s.unit]
  obtain ⟨hI,hp'⟩ := profiles hrows ha hp
  exact ⟨d, ⟨W,b,hb,hq,hf,hc,hsig,hr,fun x hx => (hh x hx).2,hcov,hrows,hI,hp',
    frame_data hcov (shifted C r hm)⟩, hg⟩

end QS.RankOneDiskWitness
