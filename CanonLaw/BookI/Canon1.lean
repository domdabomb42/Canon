import Std

namespace CanonLaw.BookI.Canon1

/- Canon 1: ecclesial scope of this Code. `latin` identifies the Latin Church
   in a supplied domain of churches. This is not a predicate of personal
   obligation, membership, territorial jurisdiction, or law in force. -/
def concerns {Church : Type} (latin church : Church) : Prop := church = latin

theorem latin_in_scope {Church : Type} (latin : Church) :
    concerns latin latin := rfl

theorem only_latin {Church : Type} (latin church : Church)
    (h : concerns latin church) : church = latin := h

theorem other_church_excluded {Church : Type} (latin church : Church)
    (h : church ≠ latin) : ¬ concerns latin church := h

theorem scope_unique {Church : Type} (latin a b : Church)
    (ha : concerns latin a) (hb : concerns latin b) : a = b := ha.trans hb.symm

end CanonLaw.BookI.Canon1
