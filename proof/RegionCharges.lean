import FixedGaps

namespace AK3.SSeven.FreeCap.Region
variable {P K A : Type} [AddCommGroup A]

noncomputable def chargeAt (r : K) (data : List (K×A)) : A := by
  classical
  exact (data.map fun p => if p.1=r then p.2 else 0).sum

theorem charge_append (r : K) (a b : List (K×A)) :
    chargeAt r (a++b) = chargeAt r a + chargeAt r b := by
  simp [chargeAt]

theorem charge_cancel (r x y : K) (e : x=y) (v : A) :
    chargeAt r [(x,v),(y,-v)]=0 := by
  classical
  subst y
  by_cases h : x=r <;> simp [chargeAt,h]

def localCharges (next opp : P → P) (E : P → Prop) (data : List (P×A)) :
    List (Boundaries next opp E × A) :=
  data.map (fun (p,v) => (Quot.mk _ (before p),v))

def projectCharges {L : Type} (f : L → K) (data : List (L×A)) : List (K×A) :=
  data.map (fun (p,v) => (f p,v))

omit [AddCommGroup A] in
theorem project_local (next opp : P → P) (E : P → Prop) (data : List (P×A)) :
    projectCharges (toRegion next opp E) (localCharges next opp E data) =
      data.map (fun (p,v) => (region next opp E (before p),v)) := by
  simp only [projectCharges,localCharges,List.map_map]
  rfl

def pairedCharges (opp : P → P) (data : List (P×A)) : List (P×A) :=
  data.flatMap (fun (p,v) => [(p,v),(opp p,-v)])

theorem paired_region_zero (next opp : P → P) (E : P → Prop)
    (closed : ∀ p, E p → E (opp p)) (data : List (P×A))
    (erased : ∀ p ∈ data, E p.1) (r : Regions next opp E) :
    chargeAt r (projectCharges (toRegion next opp E)
      (localCharges next opp E (pairedCharges opp data))) = 0 := by
  rw [project_local]
  induction data with
  | nil => simp [pairedCharges,chargeAt]
  | cons p data ih =>
    obtain ⟨x,v⟩ := p
    have xr : region next opp E (before x)=region next opp E (before (opp x)) :=
      (erased_one_region next opp E closed x (erased (x,v) (List.mem_cons_self))).2.1
    have tail : ∀ p ∈ data, E p.1 := fun p hp => erased _ (List.mem_cons_of_mem _ hp)
    change chargeAt r ([(region next opp E (before x),v),
      (region next opp E (before (opp x)),-v)] ++
        (pairedCharges opp data).map (fun (p,v) => (region next opp E (before p),v))) = 0
    rw [charge_append,charge_cancel _ _ _ xr,ih tail,zero_add]

/-- Every erased band disappears after aggregation by global region, so
adding a single exceptional charge leaves exactly its own region charged. -/
theorem only_exception (next opp : P → P) (E : P → Prop)
    (closed : ∀ p, E p → E (opp p)) (data : List (P×A)) (erased : ∀ p ∈ data, E p.1)
    (e : P) (v : A) (r : Regions next opp E) :
    chargeAt r (projectCharges (toRegion next opp E)
      (localCharges next opp E ((e,v)::pairedCharges opp data))) =
      chargeAt r [(region next opp E (before e),v)] := by
  have en := paired_region_zero next opp E closed data erased r
  rw [project_local] at en ⊢
  change chargeAt r ([(region next opp E (before e),v)] ++
    (pairedCharges opp data).map (fun (p,v) => (region next opp E (before p),v))) = _
  rw [charge_append,en,add_zero]

#print axioms paired_region_zero
#print axioms only_exception
end AK3.SSeven.FreeCap.Region
