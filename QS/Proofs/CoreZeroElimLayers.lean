module

public import QS.Proofs.CoreZeroElimLinear
import QS.Lib.Vector3

/-! Reduction of magnetic and transverse slots at the three degrees. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section FirstPair

/-! Apply the scalar Laplacian and the two divergences. Preserve the free U coefficient throughout. -/

variable {b : Background} {P : F → Prop} {u r v s : F} {j h i : ℕ}

structure Layer (j h i : ℕ) : Prop where
  lo : 15 ≤ j
  hi : j ≤ 17
  z : h < j
  y : i ≤ j
  zMin : j-7 ≤ h
  yMin : j-8 ≤ i

theorem Layer.sig (p : Layer j h i) (b : Background) : Probe b j 0 h i 10 (sig b j) :=
  sig_probe b p.lo p.hi p.zMin p.yMin

theorem Layer.pos (p : Layer j h i) : 7 ≤ h ∧ 7 ≤ i := by
  rcases p with ⟨_,_,_,_,_,_⟩
  omega

theorem System.uRep (g : System b) (a : Closed b P) (p : Layer j h i)
    (t : Floor b P (j-1) (h+1) i) :
    Rep b P j 0 h i (phi b) (U b j) := by
  obtain ⟨m,n⟩ := p.pos
  have e := adjacent (h := h) (i := i) a p.hi
    ((t .u).weaken le_rfl (by omega) (by omega))
    (fun {_} s => a.read ((g.lapU.lower a le_rfl
      (t.weaken le_rfl (by omega) (by omega))).all s.toTest))
  exact e.rep a ((t .u).weaken le_rfl (by omega) le_rfl) p.z (p.sig b)

theorem System.zRep (g : System b) (a : Closed b P) (p : Layer j h i)
    (t : Floor b P (j-1) (h+1) i)
    (q : Rep b P j 0 h i (phi b) r) :
    Rep b P j 0 h (i-1) (psi b) (fixed (ii*(c b)⁻¹)*r) := by
  obtain ⟨m,n⟩ := p.pos
  have f := p.y
  apply Rep.removeY a p.hi (by omega) ((t .z).weaken le_rfl (by omega) (by omega))
  have e : Natural b 10 (ii*(c b)⁻¹) :=
    Natural.i.mul (((nc b).inv (c_unit b)).up (by decide))
  have x := (q.weaken (show h-1+1 ≤ h by omega) (show i-1+1 ≤ i by omega)).normal a
  exact (x.mul a e).rewrite a (g.divU.lower a le_rfl (t.weaken le_rfl (by omega) (by omega)))

theorem System.wRep (g : System b) (a : Closed b P) (p : Layer j h i)
    (t : Floor b P (j-1) (h+1) i)
    (q : Rep b P j 0 h i b.projected r) :
    Rep b P j 0 h (i-1) (eta b) (fixed ii*r) := by
  obtain ⟨m,n⟩ := p.pos
  have f := p.y
  apply Rep.removeY a p.hi (by omega) ((t .w).weaken le_rfl (by omega) (by omega))
  have x := (q.weaken (show h-1+1 ≤ h by omega) (show i-1+1 ≤ i by omega)).normal a
  exact (x.mul a Natural.i).rewrite a (g.divV.lower a le_rfl
    (t.weaken le_rfl (by omega) (by omega)))

theorem Rep.toPaid (p : Rep b P j 0 h i u r) (a : Closed b P)
    (t : Floor b P (j-1) h i) (m : 0 < h) (n : 0 < i) (z : P r)
    (d : Lin b 10 0 (dd b u)) : Paid b P j 0 h i u :=
  p.promote a z m n (d.lower a le_rfl (t.weaken le_rfl (by omega) (by omega)))

theorem Rep.toPaidV (p : Rep b P j 0 h i u r) (a : Closed b P)
    (t : Floor b P (j-1) h i) (m : 0 < h) (n : 0 < i) (z : P r)
    (d : Lin b 10 0 (dd b u + v)) (w : Paid b P j 1 (h-1) (i-1) v) :
    Paid b P j 0 h i u := by
  apply p.promote a z m n
  have e := d.lower (h := h-1) (i := i-1) (j := j) a le_rfl (t.weaken le_rfl (by omega) (by omega))
  have h := e.sub a w
  rw [add_sub_cancel_right] at h
  exact h

end FirstPair

section SecondPair

/-! Solve the Laplacian for Dφ first. The only inversion to recover v is the normal force c. -/

variable {b : Background} {P : F → Prop} {u r v s : F} {j h i : ℕ}

theorem Rep.resample (p : Rep b P j 0 h i u r) (a : Closed b P)
    (e : Layer j h i) : Rep b P j 0 h i u (pick b j u) := by
  apply p.change a
  simpa only [neg_sub,pick,readout] using a.neg (p.eval (e.sig b))

theorem System.dRep (g : System b) (a : Closed b P) (p : Layer j h i)
    (t : Floor b P (j-1) (h+1) i)
    (q : ∀ {l}, Probe b j 2 (h-1) (i-2) 10 l → P (readout l (stress b (phi b)))) :
    Rep b P j 0 h i (dd b (phi b)) (pick b j (dd b (phi b))) := by
  obtain ⟨m,n⟩ := p.pos
  have r : Paid b P (j-1) 0 (h+1) i (dd b (phi b)) := g.magU.paid a le_rfl t
  have k := g.lapD.lower (j := j) (h := h-1) (i := i-2) a le_rfl
    (t.weaken le_rfl (by omega) (by omega))
  have e : Adjacent b P j h i (dd b (phi b)) := by
    apply adjacent a p.hi (r.weaken le_rfl (by omega) (by omega))
    intro l s
    have y (f : F) (h : Smooth b f) : Smooth b (lapZ b f) :=
      ((h.op (Good.z b).sm).op (Good.z b).sm).sub ((h.op (Good.y b).sm).op (Good.z b).sm)
    have z := y _ g.magU.sm
    have o : Smooth b (stress b (phi b)) := by
      simpa only [sub_sub_cancel] using z.sub g.lapD.sm
    exact a.read (a.back (a.eq (k.all s.toTest) (fr_sub z o l)) (a.unread (q s)))
  exact e.rep a (r.weaken le_rfl (by omega) le_rfl) p.z (p.sig b)

theorem System.vRep (g : System b) (a : Closed b P) (p : Layer j h i)
    (t : Floor b P (j-1) (h+1) i)
    (q : ∀ {l}, Probe b j 2 (h-1) (i-2) 10 l → P (readout l (stress b (phi b))))
    (x : Rep b P j 0 h i (phi b) r) (y : Rep b P j 0 h i (psi b) s) :
    Rep b P j 0 h i b.projected (Vj b j) := by
  obtain ⟨d,e,hd,he,eq⟩ := g.d
  have h := (g.dRep a p t q).eq a eq
  have k := ((h.sub a (y.mul a he)).sub a (x.mul a hd)).mul a
    (((nc b).inv (c_unit b)).up (by decide))
  rw [add_sub_cancel_right,add_sub_cancel_right] at k
  have w : Same b (fixed (c b)⁻¹ * (fixed (c b)*b.projected)) b.projected := by
    filter_upwards [(c_unit b).near (nc b).sm] with x hx z
    exact inv_mul_cancel_left₀ hx _
  exact (k.eq a w).resample a p

theorem System.vRep_next (g : System b) (a : Closed b P) (p : Layer j h i)
    (t : Floor b P (j-1) (h+1) i)
    (x : Rep b P j 0 (h+1) (i+1) (phi b) r) (y : Rep b P j 0 h i (psi b) s)
    (k : P (fixed (lam b)*r)) :
    Rep b P j 0 h i b.projected (Vj b j) := by
  obtain ⟨m,n⟩ := p.pos
  have z := (x.weaken (show h-1+2 ≤ h+1 by omega) (show i-2+2 ≤ i+1 by omega)).stress a
  exact g.vRep a p t (fun l => a.back (z.eval l) k)
    (x.weaken (Nat.le_succ _) (Nat.le_succ _)) y

end SecondPair

section Layers

/-! Three divisibility estimates. The exceptional stress term at degree fifteen is discharged before
using signs separately. -/

structure Table (j h i t : ℕ) : Prop where
  left : Layer j h i
  right : Layer j t (i-1)
  le : t ≤ h
  cost : j ≠ 15 → t+1 ≤ h

theorem t15 : Table 15 14 15 14 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,
   ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,le_rfl,by simp⟩

theorem t16 : Table 16 13 13 12 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,
   ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,fun _ => le_rfl⟩

theorem t17 : Table 17 11 11 10 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,
   ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,fun _ => le_rfl⟩

def Stress15 (b : Background) :=
  ∀ {l}, Probe b 15 2 13 12 10 l → Low b (readout l (stress b (phi b)))

structure Reps (b : Background) (P : F → Prop) (j h i t : ℕ) : Prop where
  u : Rep b P j 0 h i (phi b) (U b j)
  z : Rep b P j 0 h (i-1) (psi b) (fixed (ii*(c b)⁻¹)*U b j)
  v : Rep b P j 0 t (i-1) b.projected (Vj b j)
  w : Rep b P j 0 t (i-2) (eta b) (fixed ii*Vj b j)

variable {b : Background} {P Q : F → Prop} {j h i t : ℕ}

theorem System.reps (g : System b) (a : Closed b P) (p : Table j h i t)
    (f : Floor b P (j-1) (h+1) i)
    (s : Stress15 b) (l : P (fixed (lam b)*U b j)) :
    Reps b P j h i t := by
  have u := g.uRep a p.left f
  have z := g.zRep a p.left f u
  have m := p.le
  have f' : Floor b P (j-1) (t+1) (i-1) := f.weaken le_rfl (Nat.succ_le_succ m) (Nat.sub_le i 1)
  have v : Rep b P j 0 t (i-1) b.projected (Vj b j) := by
    by_cases e : j = 15
    · subst j
      refine g.vRep a p.right f' ?_ (u.weaken m (Nat.sub_le _ _)) (z.weaken m le_rfl)
      intro r q
      have e := p.right.z
      have w := p.left.y
      exact a.low (s ⟨q.toTest.relax le_rfl (by omega) (by omega),q.transverse,q.exactSize⟩)
    exact g.vRep_next a p.right f'
      (u.weaken (p.cost e) (by have := p.left.pos; omega)) (z.weaken m le_rfl) l
  exact ⟨u,z,v,g.wRep a p.right f' v⟩

theorem Reps.map (s : Reps b P j h i t) (a : ∀ {u}, P u → Q u) : Reps b Q j h i t :=
  ⟨s.u.map a,s.z.map a,s.v.map a,s.w.map a⟩

theorem Reps.floor (r : Reps b P j h i t) (g : System b) (a : Closed b P)
    (p : Table j h i t) (f : Floor b P (j-1) (h+1) i) (x : P (U b j)) (y : P (Vj b j)) :
    Floor b P j t (i-2) := by
  have m := p.le
  have z := p.right.pos
  have q : Floor b P (j-1) h i := f.weaken le_rfl (Nat.le_succ _) le_rfl
  have u := r.u.toPaid a q (by omega) (by omega) x g.magU
  have s := r.z.toPaid a (q.weaken le_rfl le_rfl (by omega)) (by omega) (by omega)
    (a.mul x (Natural.i.mul (((nc b).inv (c_unit b)).up (by decide)))) g.magZ
  have v := r.v.toPaidV a (q.weaken le_rfl m (by omega)) (by omega) (by omega) y g.magV
    (by
      unfold xx
      rw [← op_basis]
      exact (u.weaken le_rfl (by omega) (by omega)).op a (.real ((rotN b).up (by decide))))
  have w := r.w.toPaidV a (q.weaken le_rfl m (by omega)) (by omega) (by omega)
    (a.mul y Natural.i) g.magW (by
      unfold yy
      rw [← op_basis]
      exact (u.weaken le_rfl (by omega) (by omega)).op a (.real ((rotL b).up (by decide))))
  intro f h
  cases h with
  | u => exact u.weaken le_rfl m (by omega)
  | z => exact s.weaken le_rfl m (by omega)
  | v => exact v.weaken le_rfl le_rfl (by omega)
  | w => exact w

end Layers

end
end QS.CoreZero.Elim
