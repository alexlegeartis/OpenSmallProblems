import UlamTable

namespace OSP.UlamExact
private def t_e20 : Table := #[1801431260882522,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_0 : checkRows (rep 2 ++ branch 2 false) t_e20 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_4 : checkRows (rep 2 ++ branch 2 false) t_e20 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_8 : checkRows (rep 2 ++ branch 2 false) t_e20 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_12 : checkRows (rep 2 ++ branch 2 false) t_e20 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_16 : checkRows (rep 2 ++ branch 2 false) t_e20 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_20 : checkRows (rep 2 ++ branch 2 false) t_e20 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_24 : checkRows (rep 2 ++ branch 2 false) t_e20 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_28 : checkRows (rep 2 ++ branch 2 false) t_e20 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_32 : checkRows (rep 2 ++ branch 2 false) t_e20 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_36 : checkRows (rep 2 ++ branch 2 false) t_e20 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_40 : checkRows (rep 2 ++ branch 2 false) t_e20 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_44 : checkRows (rep 2 ++ branch 2 false) t_e20 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_48 : checkRows (rep 2 ++ branch 2 false) t_e20 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e20_52 : checkRows (rep 2 ++ branch 2 false) t_e20 52 53=true := by decide +kernel
private theorem rows_e20 : checkRows (rep 2 ++ branch 2 false) t_e20 0 ((rep 2 ++ branch 2 false).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e20_0 (join_rows (by decide) (by decide) rows_e20_4 (join_rows (by decide) (by decide) rows_e20_8 (join_rows (by decide) (by decide) rows_e20_12 (join_rows (by decide) (by decide) rows_e20_16 (join_rows (by decide) (by decide) rows_e20_20 (join_rows (by decide) (by decide) rows_e20_24 (join_rows (by decide) (by decide) rows_e20_28 (join_rows (by decide) (by decide) rows_e20_32 (join_rows (by decide) (by decide) rows_e20_36 (join_rows (by decide) (by decide) rows_e20_40 (join_rows (by decide) (by decide) rows_e20_44 (join_rows (by decide) (by decide) rows_e20_48 rows_e20_52)))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e20 : checkSafe (rep 2 ++ branch 2 false) t_e20 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e20_0 : checkPrefRange (rep 2 ++ branch 2 false) t_e20 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e20_8 : checkPrefRange (rep 2 ++ branch 2 false) t_e20 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e20_16 : checkPrefRange (rep 2 ++ branch 2 false) t_e20 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e20_24 : checkPrefRange (rep 2 ++ branch 2 false) t_e20 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e20_32 : checkPrefRange (rep 2 ++ branch 2 false) t_e20 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e20_40 : checkPrefRange (rep 2 ++ branch 2 false) t_e20 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e20_48 : checkPrefRange (rep 2 ++ branch 2 false) t_e20 48 53=true := by decide +kernel
private theorem pref_e20 : checkPrefixes (rep 2 ++ branch 2 false) t_e20 = true := (join_pref (by decide) (by decide) pre_e20_0 (join_pref (by decide) (by decide) pre_e20_8 (join_pref (by decide) (by decide) pre_e20_16 (join_pref (by decide) (by decide) pre_e20_24 (join_pref (by decide) (by decide) pre_e20_32 (join_pref (by decide) (by decide) pre_e20_40 pre_e20_48))))))
def cert_e20 : Certified (rep 2 ++ branch 2 false) := ⟨t_e20,rows_e20,safe_e20,pref_e20⟩
end OSP.UlamExact
