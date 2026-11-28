import AK3LiftEndpoints
import AK3Class31Map
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Solvable

/-! Finite-depth lifts with an explicit second-row error. Mathlib indexes the
lower central series at zero: layer 0 is the subgroup and layer 1 its derived
subgroup. All moves below have the literal AK(3) word semantics. -/
namespace AK3.Lift.DeepReturn
open Verify.AtomicSemantics AK3.SSeven
open FreeGroup (mk)
open scoped commutatorElement
set_option maxRecDepth 16000

abbrev F := Verify.F
abbrev f := mk fWord
abbrev r := mk rWord
abbrev e := mk eWord
abbrev X := Verify.x
abbrev Y := Verify.y

/-- Only the starting second word is killed here. -/
def R : Subgroup F := Subgroup.normalClosure ({r} : Set F)
instance : R.Normal := Subgroup.normalClosure_normal
def layer (n : ℕ) : Subgroup F := R.lowerCentralSeries n
instance (n : ℕ) : (layer n).Normal := Subgroup.lowerCentralSeries_normal R n

/-- When constructing a path which writes into the second row using f, the
relevant quotient kills the *first* word. It is distinct from Common. -/
def fNormal : Subgroup F := Subgroup.normalClosure ({f} : Set F)
instance : fNormal.Normal := Subgroup.normalClosure_normal
abbrev D := F ⧸ fNormal
def q : F →* D := QuotientGroup.mk' fNormal
private abbrev x := q X
private abbrev y := q Y

theorem f_form : f = (X⁻¹ * Y^3 * X) * (Y^4)⁻¹ := by decide +kernel
private theorem r_form : r = X^2 * (Y^5)⁻¹ * X⁻¹ * Y^5 := by decide +kernel
theorem e_form : e = X^2 * Y⁻¹ * X⁻¹ * Y := by decide +kernel

private theorem relation : x⁻¹ * y^3 * x = y^4 := by
  have h : q f = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  simpa [f_form,map_mul,mul_inv_eq_one] using h

private theorem reverse_relation : x * y^4 * x⁻¹ = y^3 := by
  rw [← relation]
  group

/-- The entire required increment has this simple image modulo the first word. -/
theorem increment_image : q (r⁻¹ * e) = y⁻¹ := by
  calc
    _ = (y^5)⁻¹ * (x*y^4*x⁻¹) * y := by simp [r_form,e_form]; group
    _ = y⁻¹ := by rw [reverse_relation]; group

/-- The element r acts on y^12 by sending it to y^9 in D. -/
private theorem r_conjugates_twelve : q r * y^12 * (q r)⁻¹ = y^9 := by
  have hback : x⁻¹ * y^12 * x = y^16 := by
    have h := congrArg (fun z : D => z^4) relation
    have hp := conj_pow (a := x⁻¹) (b := y^3) (i := 4)
    simp only [inv_inv] at hp
    simpa only [hp, ← pow_mul] using h
  have h16 : x * y^16 * x⁻¹ = y^12 := by
    have h := congrArg (fun z : D => z^4) reverse_relation
    simpa only [conj_pow, ← pow_mul] using h
  have h12 : x * y^12 * x⁻¹ = y^9 := by
    have h := congrArg (fun z : D => z^3) reverse_relation
    simpa only [conj_pow, ← pow_mul] using h
  calc
    _ = x * (x * ((y^5)⁻¹ * (x⁻¹*y^12*x) * y^5) * x⁻¹) * x⁻¹ := by
      simp [r_form,x,y,pow_two,mul_assoc]; group
    _ = x * (x * y^16 * x⁻¹) * x⁻¹ := by rw [hback]; group
    _ = y^9 := by rw [h16,h12]

def d : F := ⁅r,Y^12⁆
def liftY : F := d * (X⁻¹*d⁻¹*X)
def liftX : F := r * liftY^(-5 : ℤ) * (X * liftY^5 * X⁻¹)

private theorem d_image : q d = y^(-3 : ℤ) := by
  change q (r*Y^12*r⁻¹*(Y^12)⁻¹) = _
  simp only [map_mul,map_pow,map_inv,r_conjugates_twelve]
  group

theorem liftY_image : q liftY = y := by
  simp only [liftY,map_mul,map_inv,d_image]
  change y^(-3 : ℤ) * (x⁻¹ * (y^(-3 : ℤ))⁻¹ * x) = y
  rw [show (y^(-3 : ℤ))⁻¹ = y^3 by group, relation]
  group

theorem liftX_image : q liftX = x := by
  simp [liftX, r_form, liftY_image]; group

private theorem r_mem : r ∈ R := Subgroup.subset_normalClosure (Set.mem_singleton _)
private theorem conj_in_R (a : F) {g : F} (h : g ∈ R) : a*g*a⁻¹ ∈ R :=
  Subgroup.Normal.conj_mem inferInstance _ h _
private theorem d_mem : d ∈ R := by
  change r*Y^12*r⁻¹*(Y^12)⁻¹ ∈ R
  simpa [mul_assoc] using R.mul_mem r_mem (conj_in_R (Y^12) (R.inv_mem r_mem))

theorem liftY_mem : liftY ∈ R := by
  simpa [liftY] using R.mul_mem d_mem (conj_in_R X⁻¹ (R.inv_mem d_mem))

theorem liftX_mem : liftX ∈ R :=
  R.mul_mem (R.mul_mem r_mem (R.zpow_mem liftY_mem _))
    (conj_in_R X (R.pow_mem liftY_mem 5))

/-- One fixed recursive family; never expand it just to check membership. -/
def depthWord : ℕ → F
  | 0 => liftY
  | n+1 => ⁅liftX⁻¹,(depthWord n)^3⁆

theorem depthWord_image (n : ℕ) : q (depthWord n) = y := by
  induction n with
  | zero => exact liftY_image
  | succ n ih =>
    change q (liftX⁻¹*(depthWord n)^3*(liftX⁻¹)⁻¹*((depthWord n)^3)⁻¹) = y
    simp only [map_mul,map_inv,map_pow,ih, liftX_image, inv_inv, relation]
    group

theorem depthWord_mem (n : ℕ) : depthWord n ∈ layer n := by
  induction n with
  | zero => exact liftY_mem
  | succ n ih =>
    rw [layer,Subgroup.lowerCentralSeries_succ,Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (R.inv_mem liftX_mem) ((layer n).pow_mem ih 3)

private theorem free_generated : Subgroup.closure ({X,Y} : Set F) = ⊤ := by
  convert FreeGroup.closure_range_of (Fin 2) using 2
  ext g
  constructor
  · intro h
    rcases Set.mem_insert_iff.mp h with h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [X,Y,Verify.x,Verify.y]

/-- Exact free-group endpoint: the first row is restored, the second differs
from e by an explicit right factor in the prescribed lower central layer. -/
theorem finite_depth_exit (n : ℕ) :
    ∃ ms : List Move, evalState (wordRun ms Endpoints.start) = (f, e * depthWord n) := by
  have hw : r⁻¹ * e * depthWord n ∈ fNormal := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((r⁻¹*e)*depthWord n) = 1
    rw [map_mul, increment_image, depthWord_image, inv_mul_cancel]
  have path := NormalReturn.append_second_of_mem_normalClosure free_generated hw r
  obtain ⟨ms,hms⟩ := reach_to_moves X Y path
  refine ⟨ms, ?_⟩
  have proj := project_wordRun (MonoidHom.id F) ms Endpoints.start
  change evalState (wordRun ms Endpoints.start) = imageRun X Y ms (f,r) at proj
  rw [proj,hms]
  refine Prod.ext rfl ?_
  change r * (r⁻¹ * e * depthWord n) = e * depthWord n
  group

/-- Reflection and rotation of the regular heptagon. The relation f vanishes. -/
def seven : F →* DihedralGroup 7 := FreeGroup.lift
  (fun i => if i=0 then DihedralGroup.sr 0 else DihedralGroup.r 1)

private theorem seven_f : seven f = 1 := by
  rw [f_form]
  simp only [map_mul,map_inv,map_pow]
  decide +kernel

private def onD : D →* DihedralGroup 7 := QuotientGroup.lift fNormal seven
  (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr seven_f))

theorem seven_depthWord (n : ℕ) : seven (depthWord n) = DihedralGroup.r 1 :=
  congrArg onD (depthWord_image n)

theorem image_y_ne_one : y ≠ 1 := by
  intro h
  have bad : (DihedralGroup.r 1 : DihedralGroup 7) = 1 :=
    (congrArg onD h).trans (map_one onD)
  exact (by decide +kernel : (DihedralGroup.r 1 : DihedralGroup 7) ≠ 1) bad

private def rotations : Subgroup (DihedralGroup 7) where
  carrier := Set.range DihedralGroup.r
  one_mem' := ⟨0,rfl⟩
  mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a+b,rfl⟩
  inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨-a,rfl⟩

theorem seven_kills_second_derived : derivedSeries F 2 ≤ seven.ker := by
  have h₁ : derivedSeries (DihedralGroup 7) 1 ≤ rotations := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    cases a <;> cases b <;> exact ⟨_,rfl⟩
  have h₂ : derivedSeries (DihedralGroup 7) 2 ≤ ⊥ := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    obtain ⟨i,rfl⟩ := h₁ ha
    obtain ⟨j,rfl⟩ := h₁ hb
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    simp [add_comm]
  exact fun g hg => h₂ (map_derivedSeries_le_derivedSeries seven 2 (Subgroup.mem_map_of_mem seven hg))

/-- Even modulo F'', an increment obtained as a product of signed conjugates
of f cannot equal the required second-row increment from r to e. -/
theorem no_append_mod_second_derived (k : F) (hk : k ∈ derivedSeries F 2) :
    r⁻¹ * e * k ∉ fNormal := by
  intro hw
  have h : onD (q ((r⁻¹*e)*k)) = 1 :=
    (congrArg onD ((QuotientGroup.eq_one_iff _).mpr hw)).trans (map_one onD)
  rw [map_mul q,increment_image,map_mul,map_inv] at h
  change (DihedralGroup.r 1 : DihedralGroup 7)⁻¹ * seven k = 1 at h
  rw [show seven k = 1 from seven_kills_second_derived hk, mul_one,inv_eq_one] at h
  exact (by decide +kernel : (DihedralGroup.r 1 : DihedralGroup 7) ≠ 1) h

theorem depthWord_ne_one (n : ℕ) : depthWord n ≠ 1 := by
  intro h
  exact image_y_ne_one ((depthWord_image n).symm.trans (by rw [h,map_one]))

/-- Writing into the second row solely by signed conjugates of f can never
implement the exact increment from r to e. -/
theorem exact_increment_not_in_normalClosure : r⁻¹ * e ∉ fNormal := by
  intro h
  have hz : q (r⁻¹ * e) = 1 := (QuotientGroup.eq_one_iff _).mpr h
  rw [increment_image, inv_eq_one] at hz
  exact image_y_ne_one hz

def π (n : ℕ) : F →* F ⧸ layer n := QuotientGroup.mk' (layer n)

theorem image_suffix_injective (G : Type*) [Group G] (φ : F →* G) (moves : List Move)
    (p t : WordState)
    (same : project φ (evalState (wordRun moves p)) = project φ (evalState (wordRun moves t))) :
    project φ (evalState p) = project φ (evalState t) := by
  have h := congrArg (imageRun (φ X) (φ Y) (Class31Route.undo moves)) same
  simpa only [eval_wordRun, ← project_run, Class31Route.undoRun] using h

/-- Append the verified 62-move exit; the same list hits the fixed endpoint in
the quotient by the n-th lower central layer of the normal closure of r. -/
theorem finite_depth_endpoint (n : ℕ) :
    ∃ ms : List Move, project (π n) (evalState (wordRun ms Endpoints.start)) =
      project (π n) (evalState inputPair) ∧
      project seven (evalState (wordRun ms Endpoints.start)) ≠ project seven (evalState inputPair) := by
  obtain ⟨pre,hpre⟩ := finite_depth_exit n
  have kill : π n (depthWord n) = 1 := (QuotientGroup.eq_one_iff _).mpr (depthWord_mem n)
  have near : project (π n) (evalState (wordRun pre Endpoints.start)) =
      project (π n) (evalState targetPair) := by
    rw [hpre]
    apply Prod.ext
    · rfl
    · change π n (e*depthWord n) = π n e
      rw [map_mul,kill,mul_one]
  refine ⟨pre ++ backwardMoves, ?_, ?_⟩
  · rw [raw_append, project_wordRun, near, ← project_wordRun, backward_exact]
  · intro h
    rw [raw_append, ← backward_exact] at h
    have eq := image_suffix_injective _ seven backwardMoves _ _ h
    rw [hpre] at eq
    have hs : seven (e * depthWord n) = seven e := congrArg Prod.snd eq
    rw [map_mul,seven_depthWord,mul_eq_left] at hs
    exact (by decide +kernel : (DihedralGroup.r 1 : DihedralGroup 7) ≠ 1) hs

private theorem common_kills_layer (n : ℕ) : layer n ≤ commonMap.ker := by
  apply (R.lowerCentralSeries_le_self n).trans
  exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr Endpoint.common_r)

private theorem nilpotent_kills_layer {G : Type*} [Group G] (φ : F →* G) {n : ℕ}
    (h : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) : layer n ≤ φ.ker := by
  have le : (layer n).map φ ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
    rw [layer, Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono n le_top
  rw [h] at le
  exact fun k hk => le (Subgroup.mem_map_of_mem φ hk)

private theorem project_of_factor {G : Type*} [Group G] (n : ℕ) (φ : F →* G)
    (hk : layer n ≤ φ.ker) {p t : GroupState} (h : project (π n) p = project (π n) t) :
    project φ p = project φ t := by
  let factor := QuotientGroup.lift (layer n) φ hk
  exact Prod.ext (congrArg factor (congrArg Prod.fst h)) (congrArg factor (congrArg Prod.snd h))

/-- One and the same prefix+62 list works in C and in every group of the fixed
nilpotency bound n. Its literal endpoint is provably different. -/
theorem uniform_nilpotent_tests (n : ℕ) :
    ∃ ms : List Move, project seven (evalState (wordRun ms Endpoints.start)) ≠ project seven (evalState inputPair) ∧
      project commonMap (evalState (wordRun ms Endpoints.start)) = project commonMap (evalState inputPair) ∧
      ∀ {G : Type} [Group G] (φ : F →* G), (⊤ : Subgroup G).lowerCentralSeries n = ⊥ →
        project φ (evalState (wordRun ms Endpoints.start)) = project φ (evalState inputPair) := by
  obtain ⟨ms,hit,miss⟩ := finite_depth_endpoint n
  refine ⟨ms,miss,project_of_factor n _ (common_kills_layer n) hit,?_⟩
  intro G inst φ h
  exact project_of_factor n φ (nilpotent_kills_layer φ h) hit

/-- Affine maps of F₅, realised as permutations: X(t)=2t and Y(t)=t+1. -/
private def permX : Equiv.Perm (Fin 5) :=
  Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3
private def permY : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4
def five : F →* Equiv.Perm (Fin 5) :=
  FreeGroup.lift (fun i => if i = 0 then permX else permY)
theorem five_depthWord (n : ℕ) : five (depthWord n) = five Y := by
  have hf : five f = 1 := by
    rw [f_form,map_mul,map_inv,map_mul,map_mul,map_inv,map_pow,map_pow]
    decide +kernel
  let mapD := QuotientGroup.lift fNormal five
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hf))
  exact congrArg mapD (depthWord_image n)

/-- Insert a conjugation by k_n^4 just before the fixed suffix. It repairs the
dihedral discrepancy without changing the endpoint at the chosen depth.
The repaired path still misses the free endpoint, now witnessed modulo 5. -/
theorem repaired_endpoint (n : ℕ) :
    ∃ ms : List Move, project (π n) (evalState (wordRun ms Endpoints.start)) =
      project (π n) (evalState inputPair) ∧
      project seven (evalState (wordRun ms Endpoints.start)) = project seven (evalState inputPair) ∧
      project five (evalState (wordRun ms Endpoints.start)) ≠ project five (evalState inputPair) := by
  let k := depthWord n
  obtain ⟨pre,hpre⟩ := finite_depth_exit n
  obtain ⟨adjust,ha⟩ := Class31Map.conj_second (k^4) f (e*k)
  have prior : evalState (wordRun (pre ++ adjust) Endpoints.start) =
      (f,k^4*(e*k)*(k^4)⁻¹) := by
    rw [raw_append,eval_wordRun,hpre]; exact ha
  have kill : π n k = 1 := (QuotientGroup.eq_one_iff _).mpr (depthWord_mem n)
  have atDepth : project (π n) (evalState (wordRun (pre ++ adjust) Endpoints.start)) =
      project (π n) (evalState targetPair) := by
    rw [prior]; refine Prod.ext rfl ?_
    change π n (k^4*(e*k)*(k^4)⁻¹) = π n e
    simp [kill]
  have atSeven : project seven (evalState (wordRun (pre ++ adjust) Endpoints.start)) =
      project seven (evalState targetPair) := by
    rw [prior]; refine Prod.ext rfl ?_
    change seven (k^4*(e*k)*(k^4)⁻¹) = seven e
    simp only [map_mul,map_inv,map_pow,k,seven_depthWord]
    decide +kernel
  refine ⟨(pre ++ adjust) ++ backwardMoves, ?_, ?_, ?_⟩
  · rw [raw_append,project_wordRun,atDepth,← project_wordRun,backward_exact]
  · rw [raw_append,project_wordRun,atSeven,← project_wordRun,backward_exact]
  · intro same
    rw [raw_append, ← backward_exact] at same
    have eq := image_suffix_injective _ five backwardMoves _ _ same
    rw [prior] at eq
    have bad : five (k^4*(e*k)*(k^4)⁻¹) = five e := congrArg Prod.snd eq
    simp only [map_mul,map_inv,map_pow,k,five_depthWord] at bad
    exact (by decide +kernel : permY^4*(five e*permY)*(permY^4)⁻¹ ≠ five e) bad

open Lean in
run_cmd do
  for n in [``increment_image, ``depthWord_image, ``depthWord_mem, ``depthWord_ne_one,
            ``no_append_mod_second_derived, ``finite_depth_exit, ``finite_depth_endpoint,
            ``uniform_nilpotent_tests, ``repaired_endpoint] do
    let axioms ← Lean.collectAxioms n
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError m!"unexpected axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"

end AK3.Lift.DeepReturn
