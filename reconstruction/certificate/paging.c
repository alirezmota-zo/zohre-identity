/*
  Memory backing for the local low-RAM proof-checking run only, Linux x86-64.
  Give large data allocations a private, unlinked scratch file so the kernel
  can page them out on a machine without swap. No proof input or checker logic
  is handled here. Run in a writable private working directory.
*/
#define _GNU_SOURCE
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/stat.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdint.h>
#include <fcntl.h>
#include <unistd.h>
#include <errno.h>
#include <stdatomic.h>
static _Atomic unsigned cnt;
static struct { _Atomic uintptr_t first, last; } table[32768];
static void *map_data(void *base, size_t len, int prot, int flags, int fd, off_t off) {
    const int kind = MAP_PRIVATE|MAP_ANONYMOUS;
    if (len >= (16UL<<20) && fd == -1 && flags & MAP_ANONYMOUS) {
        char rec[119];
        int k=snprintf(rec,sizeof(rec),"block %zu KiB prot=%d flags=%x\n",len>>10,prot,flags);
        write(2,rec,k);
    }
    /* Reserve the entire allocation. Page only the prefix of the large table to disk. */
    size_t total_len=len;
    int split=(len==(2625536UL<<10)) && fd == -1 && off == 0 &&
        !(prot & PROT_EXEC) && (flags & kind)==kind &&
        !(flags & (MAP_FIXED|MAP_STACK|MAP_HUGETLB));
    if (split) len=(1088UL<<20);
    if (len >= (24UL<<20) && (len < (2400UL<<20))
         && !((len > (1220UL<<20) && len < (1400UL<<20))
           || (len > (620UL<<20) && len < (680UL<<20))
           || (len > (310UL<<20) && len < (360UL<<20))
           || (len > (154UL<<20) && len < (175UL<<20))
           || (len > (78UL<<20) && len < (90UL<<20))) && fd == -1 && off == 0 && !(prot & PROT_EXEC) &&
       (flags & kind)==kind && !(flags & (MAP_FIXED|MAP_STACK|MAP_HUGETLB))) {
        int tmp=open(".",O_RDWR|O_TMPFILE|O_CLOEXEC,0600);
        if (tmp<0) {
           char name[]=".page-XXXXXX";
           tmp=mkstemp(name);
           if(tmp>=0 && unlink(name)<0) _exit(98);
        }
        if(tmp<0 || ftruncate(tmp,(off_t)len)!=0) {perror("storage");_exit(99);}
        int shared=(flags & ~kind)|MAP_SHARED;
        if (split) {
            base=(void*)syscall(SYS_mmap,base,total_len,prot,flags,fd,off);
            if (base==MAP_FAILED) _exit(96);
            shared |= MAP_FIXED;
        }
        void *ptr=(void*)syscall(SYS_mmap,base,len,prot,shared,tmp,0);
        if (split && (ptr==MAP_FAILED || ptr!=base)) _exit(95);
        int e=errno;
        close(tmp);
        if(ptr!=MAP_FAILED){
            syscall(SYS_madvise,ptr,len,MADV_NOHUGEPAGE);
            unsigned idx=atomic_fetch_add(&cnt,1);
            if(idx>=32768) _exit(97);
            table[idx].first=(uintptr_t)ptr;
            table[idx].last=(uintptr_t)ptr+len;
        }
        errno=e;
        return ptr;
    }
    return (void*)syscall(SYS_mmap,base,len,prot,flags,fd,off);
}
void *mmap(void *base,size_t len,int prot,int flags,int fd,off_t offset){
    return map_data(base,len,prot,flags,fd,offset);
}
void *mmap64(void *base,size_t len,int prot,int flags,int fd,off64_t offset){
    return map_data(base,len,prot,flags,fd,offset);
}
int madvise(void *ptr,size_t n,int advice) {
    if(advice==MADV_HUGEPAGE) return 0;
    if (advice==MADV_DONTNEED || advice==MADV_FREE){
        uintptr_t p=(uintptr_t)ptr;
        unsigned i=atomic_load(&cnt);
        while(i--){
            if (table[i].first<=p && p+n<=table[i].last){
                if(syscall(SYS_madvise,ptr,n,MADV_REMOVE)==0) return 0;
                break;
            }
        }
    }
    return syscall(SYS_madvise,ptr,n,advice);
}
