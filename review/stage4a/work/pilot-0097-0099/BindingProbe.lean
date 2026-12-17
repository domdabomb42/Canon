import CanonLaw.Stage4.AgeAdapters

namespace CanonLaw.Stage4.BindingProbe

-- Isolated engineering probe: draft propositions, NOT approved legal rules.
#check (CanonLaw.Stage4.Pilot97.validatedCompletedYears : CanonLaw.Stage4.Pilot97.Case → CanonLaw.Ontology.PhysicalPersonId → Nat → Prop)
#check (CanonLaw.Stage4.Pilot97.majorAge : CanonLaw.Stage4.Pilot97.Case → CanonLaw.Ontology.PhysicalPersonId → Prop)
#check (CanonLaw.Stage4.Pilot97.minorAge : CanonLaw.Stage4.Pilot97.Case → CanonLaw.Ontology.PhysicalPersonId → Prop)
#check (CanonLaw.Stage4.Pilot97.infantByAge : CanonLaw.Stage4.Pilot97.Case → CanonLaw.Ontology.PhysicalPersonId → Prop)
#check (CanonLaw.Stage4.Pilot97.reasonPresumptionTriggered : CanonLaw.Stage4.Pilot97.Case → CanonLaw.Ontology.PhysicalPersonId → Prop)

def «C97_1_major» («c» : «CanonLaw».«Stage4».«Pilot97».«Case») («p» : «CanonLaw».«Ontology».«PhysicalPersonId») («n» : «Nat») : Prop :=
  ((«CanonLaw».«Stage4».«Pilot97».«validatedCompletedYears» «c» «p» «n») ∧ («n» ≥ 18)) → («CanonLaw».«Stage4».«Pilot97».«majorAge» «c» «p»)

def «C97_1_minor» («c» : «CanonLaw».«Stage4».«Pilot97».«Case») («p» : «CanonLaw».«Ontology».«PhysicalPersonId») («n» : «Nat») : Prop :=
  ((«CanonLaw».«Stage4».«Pilot97».«validatedCompletedYears» «c» «p» «n») ∧ («n» < 18)) → («CanonLaw».«Stage4».«Pilot97».«minorAge» «c» «p»)

def «C97_2_infant» («c» : «CanonLaw».«Stage4».«Pilot97».«Case») («p» : «CanonLaw».«Ontology».«PhysicalPersonId») («n» : «Nat») : Prop :=
  ((«CanonLaw».«Stage4».«Pilot97».«validatedCompletedYears» «c» «p» «n») ∧ («n» < 7)) → («CanonLaw».«Stage4».«Pilot97».«infantByAge» «c» «p»)

open CanonLaw.Ontology
open CanonLaw.Stage4.Pilot97

theorem probe_major (c : Case) (p : PhysicalPersonId) (n : Nat) :
    C97_1_major c p n := by
  intro h
  exact major_from_years c p n h.1 h.2

theorem probe_minor (c : Case) (p : PhysicalPersonId) (n : Nat) :
    C97_1_minor c p n := by
  intro h
  exact minor_from_years c p n h.1 h.2

theorem probe_infant (c : Case) (p : PhysicalPersonId) (n : Nat) :
    C97_2_infant c p n := by
  intro h
  exact ⟨n, h.1, h.2⟩

end CanonLaw.Stage4.BindingProbe
