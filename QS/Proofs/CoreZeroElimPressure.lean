module

public import QS.Proofs.CoreZeroElimLayers
import Mathlib.Tactic.Ring

/-! Pressure equations and both diagonal contractions. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Pressure

/-! Precise unprolonged forms of the sixth and seventh rows, separating the two nonzero diagonal
coefficients. -/

variable (b : Background)

def twice (u : F) := u+u
def thrice (u : F) := u+u+u
def four (u : F) := twice (twice u)
def six (u : F) := twice (thrice u)

def diagU := fixed (pivot b) * xx b (xx b (phi b))
def diagV := fixed (pivot b) * (fixed (c b) * xx b (xx b b.projected))
def main6 := twice (diagU b) + twice (fixed (c b)*xx b (vel b b.projected (eta b))) -
  six (stress b (dd b (phi b)))
def main7 := four (fixed (c b)*xx b (stress b (phi b))) + twice (diagV b)

/-- The row at second order. The unknown coefficients multiply only
the three displayed Hessians. In particular there is no unaccounted
v or w column of that order. -/
def Sixth :=
  ∃ f a d g, Lin b 10 0 f ∧ Natural b 10 a ∧ Natural b 10 d ∧ Natural b 10 g ∧
    Vanishes b a ∧ Vanishes b d ∧ Vanishes b g ∧
    Lin b 10 1 (main6 b - (lapZ b f + fixed a*xx b (xx b (phi b)) +
      fixed d*yy b (xx b (phi b)) + fixed g*xx b (xx b (psi b))))

/-- The seventh row has arbitrary lower terms through first order.
At order two retain u Hessians and all columns with vanishing multipliers. -/
inductive Weak (b : Background) : F → Prop
  | low {u : F} (h : Lin b 10 1 u) : Weak b u
  | phi2 {X Y : VF} (s : Rot b 10 X) (t : Rot b 10 Y) :
      Weak b (act X (act Y (phi b)))
  | fade {a : C} {u : F} (h : Lin b 10 2 u) (s : Natural b 10 a) (z : Vanishes b a) :
      Weak b (fixed a*u)
  | sub {u v : F} (s : Weak b u) (t : Weak b v) : Weak b (u-v)
  | mul {a : C} {u : F} (s : Weak b u) (t : Natural b 10 a) : Weak b (fixed a*u)
  | eq {u v : F} (s : Weak b u) (e : Same b u v) : Weak b v

def Seventh := Weak b (main7 b)

variable {b} {l : Word} {P Q : F → Prop} {u v r s : F} {h i j d k : ℕ}

theorem Weak.order (p : Weak b u) : Lin b 10 2 u := by
  induction p with
  | low p => exact p.raise
  | phi2 s t => exact ((Lin.var .u).dir t).dir s
  | fade h s _ => exact h.mul s
  | sub _ _ s t => exact s.sub t
  | mul _ t s => exact s.mul t
  | eq _ e s => exact s.eq e

theorem Weak.paid (p : Weak b u) (g : Levels b P Q)
    (f : Floor b P (j-1) (h+2) (i+2))
    (m : Paid b P j 0 (h+2) (i+2) (phi b)) (n : Floor b Q j (h+2) (i+2)) :
    Paid b P j 2 h i u := by
  induction p with
  | low p => exact p.lower g.small le_rfl (f.weaken le_rfl (by omega) (by omega))
  | phi2 s t =>
    rw [← op_basis,← op_basis]
    exact (m.op g.small (.real t)).op g.small (.real s)
  | fade a s z =>
    exact g.fade (a.paid g.small le_rfl f) (a.paid g.large le_rfl n) s z
  | sub _ _ a d => exact a.sub g.small d
  | mul _ t a => exact a.mul g.small t
  | eq _ e a => exact a.eq g.small e

theorem Rep.twice (p : Rep b P j d h i u r) (a : Closed b P) :
    Rep b P j d h i (twice u) (twice r) := p.add a p

theorem Rep.four (p : Rep b P j d h i u r) (a : Closed b P) :
    Rep b P j d h i (four u) (four r) := (p.twice a).twice a

theorem Rep.six (p : Rep b P j d h i u r) (a : Closed b P) :
    Rep b P j d h i (six u) (six r) := ((p.add a p).add a p).twice a

theorem Rep.zeroValue (p : Rep b P j d h i u r) (a : Closed b P)
    (q : Paid b P j d h i u) (s : Probe b j d h i k l) : P r :=
  a.forward (p.eval s) (a.read (q.all s.toTest))

end Pressure

section Column

/-! All second-order columns except the specified principal terms vanish in the filtered quotient. -/

variable {b : Background} {P Q : F → Prop} {u r v s : F} {j h i t d k : ℕ}

theorem Rep.zero (a : Closed b P) : Rep b P j 0 h i 0 0 := by
  have e : Paid b P j 0 h i 0 := by
    refine ⟨.zero,?_⟩
    intro m l p
    have q := (fr_sub (phi_order b |>.sm (input b)) (phi_order b |>.sm (input b)) l)
    rw [sub_self,sub_self] at q
    exact a.eq a.zero q.symm
  exact e.zeroRep a

theorem Reps.base (x : Reps b P j h i t) (p : Table j h i t)
    (src : Basic b u) : ∃ r, Rep b P j 0 t (i-2) u r := by
  cases src with
  | u => exact ⟨_,x.u.weaken p.le (by omega)⟩
  | z => exact ⟨_,x.z.weaken p.le (by omega)⟩
  | v => exact ⟨_,x.v.weaken le_rfl (by omega)⟩
  | w => exact ⟨_,x.w⟩

theorem Reps.lin (x : Reps b P j h i t) (p : Table j h i t) (a : Closed b P)
    (l : Lin b 10 0 u) : ∃ r, Rep b P j 0 t (i-2) u r := by
  generalize e : 0 = d at l
  induction l with
  | var s => exact x.base p s
  | zero => rw [← e]; exact ⟨_,Rep.zero a⟩
  | dir | raise => omega
  | add _ _ m n =>
    obtain ⟨_,s⟩ := m e
    obtain ⟨_,v⟩ := n e
    exact ⟨_,s.add a v⟩
  | sub _ _ m n =>
    obtain ⟨_,s⟩ := m e
    obtain ⟨_,v⟩ := n e
    exact ⟨_,s.sub a v⟩
  | mul _ g m =>
    obtain ⟨_,s⟩ := m e
    exact ⟨_,s.mul a g⟩
  | eq _ g m =>
    obtain ⟨_,s⟩ := m e
    exact ⟨_,s.eq a g⟩

theorem Levels.kill {f : C} (g : Levels b P Q) (p : Rep b P j d h i u r)
    (q : Q r) (s : Natural b 10 f) (z : Vanishes b f) :
    Rep b P j d h i (fixed f*u) 0 := by
  apply (p.mul g.small s).change g.small
  rw [sub_zero]
  exact g.drop q (s.up (by decide)) z

theorem Sixth.discard (g : Sixth b) (q : Levels b P Q) (p : Table j h i t)
    (x : Reps b P j h i t) (r : Q (U b j))
    (m : k+2 ≤ t) (n : d+2 ≤ i-2) :
    ∃ f, Rep b P j 2 k d f 0 ∧ Lin b 10 1 (main6 b - f) := by
  obtain ⟨f,a,e,w,hf,sa,se,sw,za,ze,zw,eq⟩ := g
  obtain ⟨_,h⟩ := x.lin p q.small hf
  have r₀ := (h.weaken m n).lapZ q.small
  have u := (x.u.weaken (m.trans p.le) (n.trans (Nat.sub_le i 2))).normal q.small
  have z := (x.z.weaken (m.trans p.le) (n.trans (show i-2 ≤ i-1 by omega))).normal q.small
  have r₁ := q.kill (u.normal q.small) r sa za
  have r₂ := q.kill (u.side q.small) (q.large.mul r Natural.i) se ze
  have r₃ := q.kill (z.normal q.small) (q.large.mul r
    (Natural.i.mul (((nc b).inv (c_unit b)).up (by decide)))) sw zw
  refine ⟨_,?_,eq⟩
  simpa only [add_zero,xx,yy] using ((r₀.add q.small r₁).add q.small r₂).add q.small r₃

end Column

section Six

/-! Contract the sixth row. The coefficient on V is exactly −4cλ, while the core coefficient on U is
2c²/F. -/

variable {b : Background} {P Q : F → Prop} {j h i t d k : ℕ}

theorem System.dst (g : System b) (a : Closed b P) (r : Reps b P j h i t)
    (p : Table j h i t) (s : P (fixed (lam b)*U b j))
    (m : k+2 ≤ t) (n : d+2 ≤ i-2) :
    Rep b P j 2 k d (stress b (dd b (phi b))) (fixed (c b)*(fixed (lam b)*Vj b j)) := by
  obtain ⟨f,w,hf,hw,e⟩ := g.d
  have x := (r.v.weaken m (show d+2 ≤ i-1 by omega)).mul a ((nc b).up (by decide))
  have y := (r.u.weaken (m.trans p.le) (show d+2 ≤ i by omega)).mul a hf
  have z := (r.z.weaken (m.trans p.le) (show d+2 ≤ i-1 by omega)).mul a hw
  have u := (((x.add a y).add a z).eq a e.symm).stress a
  apply u.change a
  have l := a.mul s (hf.up (by decide))
  have q := a.mul (a.mul s ((show Regular b ii from Natural.i).mul (((nc b).inv (c_unit b)).up (by decide))))
    (hw.up (by decide))
  exact a.change (a.add l q) (by ring)

theorem System.main6 (g : System b) (a : Closed b P) (r : Reps b P j h i t)
    (p : Table j h i t) (s : P (fixed (lam b)*U b j))
    (m : k+2 ≤ t) (n : d+2 ≤ i-2) :
    Rep b P j 2 k d (main6 b) (twice (fixed (pivot b)*U b j) -
      four (fixed (c b)*(fixed (lam b)*Vj b j))) := by
  have x := (((r.u.weaken (m.trans p.le) (show d+2 ≤ i by omega)).normal a).normal a).mul a
    ((npivot b).up (by decide))
  have y := ((r.v.weaken m (show d+2 ≤ i-1 by omega)).vel (r.w.weaken m n) a).normal a
  have v := y.mul a ((nc b).up (by decide))
  have u := g.dst a r p s m n
  have e := ((x.twice a).add a (v.twice a)).sub a (u.six a)
  apply e.change a
  convert a.zero using 1
  unfold four six thrice twice
  ring

def doubleC (b : Background) := (fun _ => 2) * c b
theorem doubleC_nat (b : Background) : Regular b (doubleC b) :=
  (Natural.const _).mul ((nc b).up (by decide))
theorem doubleC_unit (b : Background) : UnitAt b (doubleC b) :=
  UnitAt.mul (f := fun _ => 2) (fun _ _ => two_ne_zero) (c_unit b)

theorem cancelTwo {u : F} (a : Closed b P) (h : P (twice u)) : P u := by
  apply a.cancel (Natural.const (2:ℂ)) (fun _ _ => two_ne_zero)
  rw [show fixed (fun _ => (2:ℂ)) = (2:F) from rfl,two_mul]
  exact h

theorem Sixth.solve (g : Sixth b) (w : System b) (a : Closed b P) (p : Table j h i t) (bound : 11 ≤ i)
    (f : Floor b P (j-1) (h+1) i) (s : Stress15 b) (z : Vanishes b (lam b)) :
    Fade b P (U b j) (fixed (doubleC b)*(fixed (lam b)*Vj b j) - fixed (pivot b)*U b j) := by
  have q := a.levels (U b j)
  have u := a.generator (U b j)
  have l := q.drop u ((naturalShear b).up (by decide)) z
  have f' : Floor b (Fade b P (U b j)) (j-1) (h+1) i := f.map (fun t => a.introFade (U b j) t)
  have r := w.reps q.small p f' s l
  have m := p.right.zMin
  have n := p.right.yMin
  have y := p.left.lo
  have e : j-9+2 ≤ t := by omega
  have o : 7+2 ≤ i-2 := by omega
  obtain ⟨v,v₀,d⟩ := g.discard q p r u e o
  have h₀ := p.le
  have x := d.lower (h := j-9) (i := 7) (j := j) q.small le_rfl
    (f'.weaken le_rfl (by omega) (by omega))
  have pr := powers_probe (b := b) (j := j) (d := 2) (i := 7) (h := j-9)
    (m := 7) (n := j-9) (by omega) le_rfl le_rfl p.left.hi
  have pv := (v₀.rewrite q.small x).eval pr
  rw [sub_zero] at pv
  have k := (w.main6 q.small r p l e o).eval pr
  have k := q.small.forward k pv
  apply cancelTwo q.small
  apply q.small.change (q.small.neg k)
  rw [doubleC,show fixed ((fun _ => 2)*c b) = (2:F)*fixed (c b) from rfl]
  unfold four twice
  ring

end Six

section Seven

/-! Recover the V coefficient one degree below the highest symbol in the seventh row. The entire top
stress block vanishes on the core. -/

structure VanBlock (b : Background) : Prop where
  a : Vanishes b (nn b)
  d : Vanishes b (nl b)
  e : Vanishes b (ln b)
  g : Vanishes b (ll b)

variable {b : Background} {P Q : F → Prop} {u r v s t₀ : F} {l : Word} {j h i t d k : ℕ}

theorem Paid.xx (p : Paid b P j d (h+1) (i+1) u) (a : Closed b P) :
    Paid b P j (d+1) h i (xx b u) := by
  unfold Elim.xx
  rw [← op_basis]
  exact p.op a (.real ((rotN b).up (by decide)))

theorem Paid.yy (p : Paid b P j d (h+1) (i+1) u) (a : Closed b P) :
    Paid b P j (d+1) h i (yy b u) := by
  unfold Elim.yy
  rw [← op_basis]
  exact p.op a (.real ((rotL b).up (by decide)))

theorem VanBlock.stress (z : VanBlock b) (a : Levels b P Q)
    (s : Paid b P j 0 (k+2) (d+2) u)
    (p : Rep b Q (j+1) 0 (k+2) (d+2) u r) :
    Rep b P (j+1) 2 k d (stress b u) (fixed (lam b)*r) := by
  have x := a.top (j := j+1) ((s.xx a.small).xx a.small) ((p.normal a.large).normal a.large)
    ((nnn b).up (by decide)) z.a
  have y := a.top (j := j+1) ((s.yy a.small).xx a.small) ((p.side a.large).normal a.large)
    ((nnl b).up (by decide)) z.d
  have v := a.top (j := j+1) ((s.xx a.small).yy a.small) ((p.normal a.large).side a.large)
    ((nln b).up (by decide)) z.e
  have w := a.top (j := j+1) ((s.yy a.small).yy a.small) ((p.side a.large).side a.large)
    ((nll b).up (by decide)) z.g
  rw [← stress_factor]
  convert ((x.add a.small y).add a.small v).add a.small w using 1 <;> first | rfl | ring

theorem Seventh.read (e : Seventh b) (z : VanBlock b) (a : Levels b P Q)
    (f : Floor b P (j-1) (h+2) (i+2))
    (n : Floor b Q j (h+2) (i+2))
    (s : Paid b P j 0 (h+3) (i+3) (phi b))
    (v : Rep b P j 0 (h+2) (i+2) b.projected r)
    (u : Rep b Q (j+1) 0 (h+3) (i+3) (phi b) t₀)
    (m₀ : j ≤ 16) (w : Probe b j 2 h i 10 l) :
    P (fixed (doubleC b)*(fixed (lam b)*t₀) + fixed (pivot b)*(fixed (c b)*r)) := by
  have sm := a.small
  have q := ((z.stress a s u).normal sm).mul sm ((nc b).up (by decide))
  have t := (((v.normal sm).normal sm).mul sm ((nc b).up (by decide))).mul sm
    ((npivot b).up (by decide))
  have w' : Probe b (j+1) 3 h i 10 l := by
    have m := w.exactSize
    refine ⟨⟨w.toFits,w.start,?_,by omega⟩,w.transverse,by omega⟩
    omega
  have k := (q.four sm).eval w'
  have g := (t.twice sm).eval w
  have y := Weak.paid e a f (s.weaken le_rfl (by omega) (by omega)) n
  have p := sm.read (y.all w.toTest)
  have m := (fr_plus ((q.four sm).lower.order.sm (input b)) ((t.twice sm).lower.order.sm (input b)) l)
  have i := sm.eq p (m.mul factor)
  rw [mul_add] at i
  apply cancelTwo sm
  apply sm.change (sm.sub i (sm.add k g))
  rw [doubleC,show fixed ((fun _ => 2)*c b) = (2:F)*fixed (c b) from rfl]
  unfold readout four twice
  ring

theorem Seventh.solve (e : Seventh b) (z : VanBlock b) (g : System b)
    (b₀ : Stress15 b) (a : Closed b P) (p : Table j h i t)
    (n : Layer (j+1) k d) (kd : 9 ≤ d) (kh : j-8+3 ≤ k)
    (f : Floor b P (j-1) (h+1) i) (s : P (U b j))
    (cost : k+1 ≤ t) (cost' : d ≤ i-2) :
    Fade b P (Vj b j) (fixed (doubleC b)*(fixed (lam b)*U b (j+1)) +
      fixed (pivot b)*(fixed (c b)*Vj b j)) := by
  have q := a.levels (Vj b j)
  have r := g.reps a p f b₀ (a.mul s ((naturalShear b).up (by decide)))
  have f' : Floor b (Extend b P (Vj b j)) (j-1) (h+1) i := f.map (fun t => a.incl (Vj b j) t)
  have w : Floor b (Extend b P (Vj b j)) j t (i-2) := (r.map (fun x => a.incl (Vj b j) x)).floor g q.large p f'
    (a.incl _ s) (a.generator _)
  have y := g.uRep q.large n (w.weaken le_rfl cost cost')
  have v := n.zMin
  have l := n.yMin
  have m := n.hi
  have lo := p.left.lo
  have h₀ := p.le
  have h₁ := (n.pos).2
  have f₀ : Floor b (Fade b P (Vj b j)) (j-1) (h+1) i := f.map (fun x => a.introFade (Vj b j) x)
  have u := r.u.toPaid a (f.weaken le_rfl (Nat.le_succ _) le_rfl)
    (by omega) (by omega) s g.magU
  have pr := powers_probe (b := b) (j := j) (d := 2) (i := 6) (h := j-8)
    (m := 6) (n := j-8) (by omega) le_rfl le_rfl (by omega)
  exact e.read z q (f₀.weaken le_rfl (by omega) (by omega))
    (w.weaken le_rfl (by omega) (by omega))
    ((u.map (fun x => a.introFade (Vj b j) x)).weaken le_rfl (by omega) (by omega))
    ((r.v.map (fun x => a.introFade (Vj b j) x)).weaken (by omega) (by omega))
    (y.weaken (by omega) (by omega)) (by omega) pr

end Seven

section Diagonal

/-! Both diagonal coefficients survive. Only invert 2c or a unit modified by a coefficient vanishing on the core. -/

variable {b : Background} {P : F → Prop} {j h i t k d : ℕ} {u v : F} {a : C}

def UnitLink (b : Background) (P : F → Prop) (v u : F) :=
  ∃ a, Regular b a ∧ UnitAt b a ∧ P (v-fixed a*u)

theorem unitLink (s : Closed b P) (e : Regular b a) (w : UnitAt b a)
    (p : Fade b P u (fixed (doubleC b)*v - fixed a*u)) : UnitLink b P v u := by
  obtain ⟨f,t,z,m⟩ := p
  have h : UnitAt b (a+f) := fun x hx => by
    simpa only [Pi.add_apply,z x hx,add_zero] using w x hx
  have g := doubleC_unit b
  have q := doubleC_nat b
  refine ⟨_,(q.inv g).mul (e.add t),g.inv.mul h,?_⟩
  apply s.eq (s.mul m (q.inv g))
  filter_upwards [g.near q.sm] with x hx y
  simp only [fixed,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.inv_apply]
  rw [mul_sub,mul_sub,inv_mul_cancel_left₀ hx]
  ring

theorem UnitLink.reverse (p : UnitLink b P v u) (s : Closed b P) : Extend b P v u := by
  obtain ⟨f,t,w,m⟩ := p
  refine ⟨_,t.inv w,?_⟩
  apply s.eq (s.neg (s.mul m (t.inv w)))
  filter_upwards [w.near t.sm] with x hx y
  simp only [fixed,Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,Pi.neg_apply]
  rw [mul_sub,inv_mul_cancel_left₀ hx,neg_sub]

theorem Sixth.link (g : Sixth b) (w : System b) (a : Closed b P) (p : Table j h i t)
    (bound : 11 ≤ i) (f : Floor b P (j-1) (h+1) i) (s : Stress15 b) (z : Vanishes b (lam b)) :
    UnitLink b P (fixed (lam b)*Vj b j) (U b j) :=
  unitLink a ((npivot b).up (by decide)) (pivot_unit b) (g.solve w a p bound f s z)

theorem Seventh.link (e : Seventh b) (z : VanBlock b) (g : System b)
    (b₀ : Stress15 b) (a : Closed b P) (p : Table j h i t)
    (n : Layer (j+1) k d) (kd : 9 ≤ d) (kh : j-8+3 ≤ k)
    (f : Floor b P (j-1) (h+1) i) (s : P (U b j))
    (cost : k+1 ≤ t) (cost' : d ≤ i-2) :
    UnitLink b P (fixed (lam b)*U b (j+1)) (Vj b j) := by
  have w := e.solve z g b₀ a p n kd kh f s cost cost'
  have r : UnitAt b (-(pivot b*c b)) :=
    fun x hx => neg_ne_zero.mpr (((pivot_unit b).mul (c_unit b)) x hx)
  apply unitLink a ((((npivot b).mul (nc b)).neg).up (by decide)) r
  rw [show fixed (-(pivot b*c b)) = -(fixed (pivot b)*fixed (c b)) from rfl,
    neg_mul,mul_assoc,sub_neg_eq_add]
  exact w

end Diagonal

end
end QS.CoreZero.Elim
