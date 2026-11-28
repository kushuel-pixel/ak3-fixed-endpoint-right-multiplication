import RelativePresentation

namespace AK3.SSeven.Relative
open Monoid.Coprod
noncomputable section

/-- A signed relator face together with a path to its base occurrence. -/
structure BasedCell where
  sheet : Sheet
  positive : Bool
  stem : Ambient

def BasedCell.read (c : BasedCell) : Ambient :=
  c.stem * (if c.positive then rel c.sheet else (rel c.sheet)⁻¹) * c.stem⁻¹

def BasedCell.flip (c : BasedCell) : BasedCell := ⟨c.sheet,!c.positive,c.stem⟩

theorem BasedCell.read_flip (c : BasedCell) : c.flip.read = c.read⁻¹ := by
  rcases c with ⟨s,b,g⟩
  cases b <;> simp [BasedCell.flip,BasedCell.read] <;> group

def readCells (cs : List BasedCell) : Ambient := (cs.map BasedCell.read).prod

theorem readCells_append (cs ds : List BasedCell) : readCells (cs++ds)=readCells cs*readCells ds := by
  simp [readCells]

theorem readCells_inverse (cs : List BasedCell) :
    readCells (cs.reverse.map BasedCell.flip)=(readCells cs)⁻¹ := by
  induction cs with
  | nil => simp [readCells]
  | cons a cs ih =>
    rw [List.reverse_cons,List.map_append,readCells_append,ih]
    simp [readCells,BasedCell.read_flip,mul_inv_rev]

theorem cell_in_relNorm (c : BasedCell) : c.read ∈ relNorm := by
  have base : rel c.sheet ∈ relNorm := Subgroup.subset_normalClosure ⟨c.sheet,rfl⟩
  have s : (if c.positive then rel c.sheet else (rel c.sheet)⁻¹) ∈ relNorm := by
    split
    · exact base
    · exact relNorm.inv_mem base
  exact relNormNormal.conj_mem _ s c.stem

theorem product_in_relNorm (cs : List BasedCell) : readCells cs ∈ relNorm := by
  induction cs with
  | nil => exact relNorm.one_mem
  | cons c cs ih => exact relNorm.mul_mem (cell_in_relNorm c) ih

/-- All kernel witnesses are finite products of signed conjugated relation
cells; in this relative group the order-five factors are already built in. -/
theorem literal_product_iff (a : Ambient) :
    a ∈ relNorm ↔ ∃ cs : List BasedCell, readCells cs=a := by
  constructor
  · intro h
    change a ∈ Subgroup.closure (Group.conjugatesOfSet relSet) at h
    induction h using Subgroup.closure_induction with
    | mem g h =>
      rcases Group.mem_conjugatesOfSet_iff.mp h with ⟨_,⟨i,rfl⟩,c⟩
      obtain ⟨b,eq⟩ := isConj_iff.mp c
      exact ⟨[⟨i,true,b⟩],by simpa [readCells,BasedCell.read] using eq⟩
    | one => exact ⟨[],rfl⟩
    | mul g h _ _ eg eh =>
      obtain ⟨p,rfl⟩ := eg
      obtain ⟨q,rfl⟩ := eh
      exact ⟨p++q,readCells_append p q⟩
    | inv g _ eg =>
      obtain ⟨p,rfl⟩ := eg
      exact ⟨p.reverse.map BasedCell.flip,readCells_inverse p⟩
  · rintro ⟨p,rfl⟩
    exact product_in_relNorm p

theorem yA_ne : yA≠1 := by
  intro h
  have e : (inl coeffY : Ambient)=inl 1 := h.trans (MonoidHom.map_one inl).symm
  exact coeffY_ne (inl_injective e)

theorem collapse_has_nonempty_cells (h : yQ=1) :
    ∃ cs : List BasedCell, cs≠[] ∧ readCells cs=yA := by
  obtain ⟨p,eq⟩ := (literal_product_iff yA).mp (collapse_relative_kernel h).2
  refine ⟨p,?_,eq⟩
  rintro rfl
  exact yA_ne eq.symm

#print axioms literal_product_iff
#print axioms collapse_has_nonempty_cells
end
end AK3.SSeven.Relative
