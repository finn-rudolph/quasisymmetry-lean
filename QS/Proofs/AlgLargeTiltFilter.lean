module

public import QS.Proofs.AlgLargeTiltFlat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The row combination eliminating the first radial mode. Both error
terms have the same quadratic support and the same off-section tail. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {x y w : A}
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ}

namespace Frame.error

theorem add (a : p.error w x) (b : p.error w y) : p.error w (x+y) := by
  obtain ⟨e,z,hz,t⟩ := a
  obtain ⟨f,u,hu,r⟩ := b
  exact ⟨add_mem e f,z+u,.add hz hu,by rw [add_sub_add_comm]; exact add_mem t r⟩

theorem scale (a : p.error w x) (c : ℂ) : p.error w (algebraMap ℂ A c*x) := by
  obtain ⟨e,z,hz,t⟩ := a
  exact ⟨Ideal.mul_mem_left _ _ e,_,.scale c hz,by rw [← mul_sub]; exact Ideal.mul_mem_left _ _ t⟩

theorem num (a : p.error w x) (n : ℕ) [n.AtLeastTwo] : p.error w ((ofNat(n):A)*x) := by
  simpa only [map_ofNat] using a.scale (ofNat(n):ℂ)

theorem sub (a : p.error w x) (b : p.error w y) : p.error w (x-y) :=
  by simpa [sub_eq_add_neg] using a.add (b.scale (-1))

theorem half (a : p.error w (2*x)) : p.error w x := by
  have v := a.scale (1/2)
  have he : algebraMap ℂ A (1/2)*2 = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) 2,← map_mul]; norm_num
  rwa [← mul_assoc,he,one_mul] at v

theorem tail (a : x ∈ p.off w) (b : y ∈ p.normal w) : p.error w (x*y) := by
  refine ⟨Ideal.mul_mem_right _ _ a,0,.zero,?_⟩
  have t := Ideal.mul_mem_mul a b
  rw [off,Ideal.sup_mul,mul_assoc,mul_assoc,← pow_succ] at t
  rw [sub_zero,pow_two]
  exact t

theorem pair (a : x ∈ p.slots) (b : y ∈ p.offSlots p.slots) : p.error w (x*y) := by
  have mem : ∀ t ∈ p.slots, t ∈ p.normal w := by
    intro t ht
    simp only [slots,basic,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p.na w
    · exact p.nb w
    · exact p.ns w
    · exact p.nu w
    · exact p.nv w
    · exact p.nc w
    · exact p.nU w
    · exact p.nV w
    all_goals exact Ideal.mul_mem_left _ _ (p.nc w)
  have side : y ∈ p.side w := by
    rcases b with hb|⟨t,ht,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
      rcases hb with rfl|rfl|rfl
      · exact p.cside w
      all_goals exact Ideal.mul_mem_left _ _ (p.cside w)
    change p.l*p.y*t ∈ p.side w
    rw [mul_assoc]; exact p.lside w (Ideal.mul_mem_left _ _ (mem _ ht))
  refine ⟨?_,x*y,.of ⟨x,a,y,b,rfl⟩,by rw [sub_self]; exact zero_mem _⟩
  rw [p.off_eq,mul_comm x y]
  exact Ideal.mul_mem_mul side (mem _ a)

end Frame.error

namespace Flat

variable (f : Flat p E h w)

def rev := p.pressure 0 (algebraMap ℂ A h) w+360*f.t+108*f.k₀
def errA := -4*E p.a-p.radial 0+4*f.t+6*f.k₀

theorem rev_eq : f.rev = -36*f.radial-12*w+quad h (product2 p.val p.val)+
    cube (product3 p.val)+fourth (product4 p.val) := by
  rw [rev,grouping,radial]; ring

theorem at_t : E f.t - 2*f.t = 2*((f.ρ-1)*f.t)+
    2*(algebraMap ℂ A f.e*(p.a*(p.l*p.y*p.u))+algebraMap ℂ A f.f*(p.a*(p.l*p.y*p.v))+
       algebraMap ℂ A f.e*(p.b*(p.l*p.y*p.v))-algebraMap ℂ A f.f*(p.b*(p.l*p.y*p.u))) := by
  simp only [t,Frame.tilt,E.leibniz,map_add,E.map_algebraMap,smul_eq_mul,f.dl,f.dy,f.du,f.dv]
  ring

theorem at_k : E f.k₀ - 6*f.k₀ =
    2*((f.ρ-1)*f.k₀)+4*(algebraMap ℂ A f.k*(p.a*(p.y*p.c))-algebraMap ℂ A f.k*(p.u*(p.y*p.c))) := by
  simp only [k₀,Frame.kick,E.leibniz,E.map_algebraMap,smul_eq_mul,f.dy,f.dc]
  ring

theorem err_t : p.error w (E f.t - 2*f.t) := by
  rw [f.at_t]
  have z {x y : A} (a : x ∈ p.slots) (b : y ∈ p.slots) : p.error w (x*(p.l*p.y*y)) :=
    .pair a (.inr ⟨_,b,rfl⟩)
  have a : p.a ∈ p.slots := by simp [Frame.slots]
  have b : p.b ∈ p.slots := by simp [Frame.slots]
  have u : p.u ∈ p.slots := by simp [Frame.slots,Frame.basic]
  have v : p.v ∈ p.slots := by simp [Frame.slots,Frame.basic]
  exact ((Frame.error.tail f.rate f.tn).num 2).add
    (((((z a u).scale f.e).add ((z a v).scale f.f)).add ((z b v).scale f.e)).sub
      ((z b u).scale f.f) |>.num 2)

theorem err_k : p.error w (E f.k₀ - 6*f.k₀) := by
  rw [f.at_k]
  have z {x : A} (a : x ∈ p.slots) : p.error w (x*(p.y*p.c)) :=
    .pair a (.inl (by simp))
  have a : p.a ∈ p.slots := by simp [Frame.slots]
  have u : p.u ∈ p.slots := by simp [Frame.slots,Frame.basic]
  exact ((Frame.error.tail f.rate f.kn).num 2).add
    ((((z a).scale f.k).sub ((z u).scale f.k)).num 4)

theorem rate_eq : 2*(E f.radial-f.radial-drift (product2 p.val p.val)) =
    40*((f.ρ-1)*p.u)+12*((f.ρ-1)*(p.y*p.u))-5*f.errA-
      20*(E f.t-2*f.t)-6*(E f.k₀-6*f.k₀) := by
  simp only [radial,map_add,map_sub,
    E.leibniz,smul_eq_mul,show E 10 = 0 from E.map_natCast 10,
    show E 3 = 0 from E.map_natCast 3,f.du,f.dv,f.dy,errA,Frame.radial]
  simp only [drift,product2,Frame.val,Algebra.smul_def,map_ofNat]
  ring

theorem residual : p.error w (E f.radial-f.radial-drift (product2 p.val p.val)) := by
  apply Frame.error.half
  rw [f.rate_eq]
  exact (((((Frame.error.tail f.rate (p.nu w)).num 40).add
    ((Frame.error.tail f.rate (p.nU w)).num 12)).sub (f.da.num 5)).sub (f.err_t.num 20)).sub
    (f.err_k.num 6)

end Flat
end
end QS.LargeTilt
