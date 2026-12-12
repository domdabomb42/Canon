namespace CanonLaw

/-- Legal roles may overlap; no exclusive sum type is imposed. -/
structure Person where
  key : String
  deriving Repr, DecidableEq, BEq

structure JuridicPerson where
  key : String
  deriving Repr, DecidableEq, BEq

inductive Role where
  | faithful | cleric | bishop | ordinary | pastor | religious | lay
  deriving Repr, DecidableEq, BEq

structure RoleAssignment where
  person : Person
  role : Role
  deriving Repr

structure Office where
  key : String
  deriving Repr, DecidableEq

structure Jurisdiction where
  key : String
  deriving Repr, DecidableEq

inductive Sacrament where
  | baptism | confirmation | eucharist | penance | anointing | orders | matrimony
  deriving Repr, DecidableEq

structure JuridicAct where
  key : String
  deriving Repr, DecidableEq

inductive Modality where
  | obligation | permission | prohibition | right | competence
  deriving Repr, DecidableEq

inductive ActStatus where
  | valid | invalid | licit | illicit | undetermined
  deriving Repr, DecidableEq

structure Condition where
  description : String
  deriving Repr

structure Exception where
  description : String
  deriving Repr

structure Dispensation where
  key : String
  issuer : String
  deriving Repr

structure Penalty where
  key : String
  deriving Repr

structure TimeInterval where
  starts : Option String := none
  ends : Option String := none
  deriving Repr

structure CanonRef where
  canon : Nat
  paragraph : Option Nat := none
  item : Option Nat := none
  deriving Repr, DecidableEq

/-- Metadata for a preserved source-page variant; legal force is not inferred. -/
structure WitnessMeta where
  key : String
  versionHint : String
  sourceUrl : String
  textSha256 : String
  spanStart : Nat
  spanEnd : Nat
  languageStatus : String
  editorial : Bool
  deriving Repr

structure Citation where
  sourceCanon : Nat
  target : CanonRef
  surface : String
  sourceUrl : String
  language : String
  structuralCheck : String
  parseStatus : String := "unreviewed"
  deriving Repr

structure Amendment where
  instrument : String
  promulgated : Option String := none
  effective : Option String := none
  affected : List CanonRef := []
  sourceUrl : String
  deriving Repr

inductive EvidenceKind where
  | assumption | definition | sourceAssertion | theorem
  deriving Repr, DecidableEq

inductive ClauseStatus where
  | structuralOnly | preliminarySemantic | mechanicallyVerified
  | awaitingAstraReview | requiresHumanExpertise
  deriving Repr, DecidableEq

structure Clause where
  identifier : String
  latin : Option String
  english : Option String
  status : ClauseStatus
  alignmentStatus : String := "unreviewed"
  englishLanguageStatus : String := "unreviewed"
  deriving Repr

structure Canon where
  number : Nat
  book : Nat
  latin : String
  english : Option String
  latinUrl : String
  englishUrl : String
  clauses : Array Clause
  sourceEditionCurrentVerified : Bool := false
  latinWitnesses : Array WitnessMeta := #[]
  englishWitnesses : Array WitnessMeta := #[]
  latinVersionStatus : String := "unreviewed"
  englishVersionStatus : String := "unreviewed"
  versionAssessment : String := "unreviewed"
  hierarchy : List String := []
  candidateAmendments : List String := []
  deriving Repr

end CanonLaw
