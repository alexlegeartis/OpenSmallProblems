import UlamTable

namespace OSP.UlamExact
private def t_e21 : Table := #[460605643299251802,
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
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_0 : checkRows (rep 2 ++ branch 2 true) t_e21 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_4 : checkRows (rep 2 ++ branch 2 true) t_e21 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_8 : checkRows (rep 2 ++ branch 2 true) t_e21 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_12 : checkRows (rep 2 ++ branch 2 true) t_e21 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_16 : checkRows (rep 2 ++ branch 2 true) t_e21 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_20 : checkRows (rep 2 ++ branch 2 true) t_e21 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_24 : checkRows (rep 2 ++ branch 2 true) t_e21 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_28 : checkRows (rep 2 ++ branch 2 true) t_e21 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_32 : checkRows (rep 2 ++ branch 2 true) t_e21 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_36 : checkRows (rep 2 ++ branch 2 true) t_e21 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_40 : checkRows (rep 2 ++ branch 2 true) t_e21 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_44 : checkRows (rep 2 ++ branch 2 true) t_e21 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_48 : checkRows (rep 2 ++ branch 2 true) t_e21 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_52 : checkRows (rep 2 ++ branch 2 true) t_e21 52 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_56 : checkRows (rep 2 ++ branch 2 true) t_e21 56 60=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e21_60 : checkRows (rep 2 ++ branch 2 true) t_e21 60 61=true := by decide +kernel
private theorem rows_e21 : checkRows (rep 2 ++ branch 2 true) t_e21 0 ((rep 2 ++ branch 2 true).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e21_0 (join_rows (by decide) (by decide) rows_e21_4 (join_rows (by decide) (by decide) rows_e21_8 (join_rows (by decide) (by decide) rows_e21_12 (join_rows (by decide) (by decide) rows_e21_16 (join_rows (by decide) (by decide) rows_e21_20 (join_rows (by decide) (by decide) rows_e21_24 (join_rows (by decide) (by decide) rows_e21_28 (join_rows (by decide) (by decide) rows_e21_32 (join_rows (by decide) (by decide) rows_e21_36 (join_rows (by decide) (by decide) rows_e21_40 (join_rows (by decide) (by decide) rows_e21_44 (join_rows (by decide) (by decide) rows_e21_48 (join_rows (by decide) (by decide) rows_e21_52 (join_rows (by decide) (by decide) rows_e21_56 rows_e21_60)))))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e21 : checkSafe (rep 2 ++ branch 2 true) t_e21 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_0 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_8 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_16 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_24 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_32 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_40 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_48 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 48 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e21_56 : checkPrefRange (rep 2 ++ branch 2 true) t_e21 56 61=true := by decide +kernel
private theorem pref_e21 : checkPrefixes (rep 2 ++ branch 2 true) t_e21 = true := (join_pref (by decide) (by decide) pre_e21_0 (join_pref (by decide) (by decide) pre_e21_8 (join_pref (by decide) (by decide) pre_e21_16 (join_pref (by decide) (by decide) pre_e21_24 (join_pref (by decide) (by decide) pre_e21_32 (join_pref (by decide) (by decide) pre_e21_40 (join_pref (by decide) (by decide) pre_e21_48 pre_e21_56)))))))
def cert_e21 : Certified (rep 2 ++ branch 2 true) := ⟨t_e21,rows_e21,safe_e21,pref_e21⟩
end OSP.UlamExact
