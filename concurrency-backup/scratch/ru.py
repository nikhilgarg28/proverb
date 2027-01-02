import subprocess,resource,sys,time
a=resource.getrusage(resource.RUSAGE_CHILDREN);t=time.time();subprocess.run(sys.argv[1:]);e=time.time()-t;b=resource.getrusage(resource.RUSAGE_CHILDREN)
print(sys.argv[1][-12:],*sys.argv[2:],f"wall {e:.2f} user {b.ru_utime-a.ru_utime:.2f} sys {b.ru_stime-a.ru_stime:.2f} sleeps {b.ru_nvcsw-a.ru_nvcsw} preempt {b.ru_nivcsw-a.ru_nivcsw}")
