import UlamTable

namespace OSP.UlamExact
private def t_ret4 : Table := #[2622861238608356954,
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
1370,
6,
342,
174,
426,
46,
106,
14,
26,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_0 : checkRows (rep 4 ++ qshort 4) t_ret4 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_4 : checkRows (rep 4 ++ qshort 4) t_ret4 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_8 : checkRows (rep 4 ++ qshort 4) t_ret4 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_12 : checkRows (rep 4 ++ qshort 4) t_ret4 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_16 : checkRows (rep 4 ++ qshort 4) t_ret4 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_20 : checkRows (rep 4 ++ qshort 4) t_ret4 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_24 : checkRows (rep 4 ++ qshort 4) t_ret4 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_28 : checkRows (rep 4 ++ qshort 4) t_ret4 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_32 : checkRows (rep 4 ++ qshort 4) t_ret4 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_36 : checkRows (rep 4 ++ qshort 4) t_ret4 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_40 : checkRows (rep 4 ++ qshort 4) t_ret4 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_44 : checkRows (rep 4 ++ qshort 4) t_ret4 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_48 : checkRows (rep 4 ++ qshort 4) t_ret4 48 52=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_52 : checkRows (rep 4 ++ qshort 4) t_ret4 52 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_56 : checkRows (rep 4 ++ qshort 4) t_ret4 56 60=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_ret4_60 : checkRows (rep 4 ++ qshort 4) t_ret4 60 62=true := by decide +kernel
private theorem rows_ret4 : checkRows (rep 4 ++ qshort 4) t_ret4 0 ((rep 4 ++ qshort 4).length+1)=true :=
  (join_rows (by decide) (by decide) rows_ret4_0 (join_rows (by decide) (by decide) rows_ret4_4 (join_rows (by decide) (by decide) rows_ret4_8 (join_rows (by decide) (by decide) rows_ret4_12 (join_rows (by decide) (by decide) rows_ret4_16 (join_rows (by decide) (by decide) rows_ret4_20 (join_rows (by decide) (by decide) rows_ret4_24 (join_rows (by decide) (by decide) rows_ret4_28 (join_rows (by decide) (by decide) rows_ret4_32 (join_rows (by decide) (by decide) rows_ret4_36 (join_rows (by decide) (by decide) rows_ret4_40 (join_rows (by decide) (by decide) rows_ret4_44 (join_rows (by decide) (by decide) rows_ret4_48 (join_rows (by decide) (by decide) rows_ret4_52 (join_rows (by decide) (by decide) rows_ret4_56 rows_ret4_60)))))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_ret4 : checkSafe (rep 4 ++ qshort 4) t_ret4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_0 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_8 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_16 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_24 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_32 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_40 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_48 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 48 56=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_ret4_56 : checkPrefRange (rep 4 ++ qshort 4) t_ret4 56 62=true := by decide +kernel
private theorem pref_ret4 : checkPrefixes (rep 4 ++ qshort 4) t_ret4 = true := (join_pref (by decide) (by decide) pre_ret4_0 (join_pref (by decide) (by decide) pre_ret4_8 (join_pref (by decide) (by decide) pre_ret4_16 (join_pref (by decide) (by decide) pre_ret4_24 (join_pref (by decide) (by decide) pre_ret4_32 (join_pref (by decide) (by decide) pre_ret4_40 (join_pref (by decide) (by decide) pre_ret4_48 pre_ret4_56)))))))
def cert_ret4 : Certified (rep 4 ++ qshort 4) := ⟨t_ret4,rows_ret4,safe_ret4,pref_ret4⟩
end OSP.UlamExact
