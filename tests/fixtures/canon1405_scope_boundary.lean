import CanonLaw.BookVII.Parallel.Agent1

open CanonLaw.BookVII.Parallel.Agent1

example (c : ReservedCase)
    (outside : c.caseFallsWithinCanon1401EcclesiasticalDomain = false) :
    reservationForum c = .outsideEcclesiasticalDomain :=
  canon1405_case_outside_canon1401_has_no_ecclesiastical_forum_assignment c outside

example (c : ReservedCase)
    (outside : c.caseFallsWithinCanon1401EcclesiasticalDomain = false)
    (highestOffice : c.highestStateOfficeHolder = true) :
    reservationForum c ≠ .romanPontiff := by
  simp [reservationForum, outside]

example (c : ReservedCase)
    (within : c.caseFallsWithinCanon1401EcclesiasticalDomain = true)
    (highestOffice : c.highestStateOfficeHolder = true) :
    reservationForum c = .romanPontiff :=
  canon1405p1i1_highest_state_office_case_is_pontifical c within highestOffice
